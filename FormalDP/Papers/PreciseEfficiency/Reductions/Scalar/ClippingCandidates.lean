import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information

/-! # Reductions / Scalar / ClippingCandidates -/


noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The two-threshold clipped affine function from `eq:trans-scalar-clipping`. -/
def clippedAffineValue (a b z : ℝ) : ℝ := min (max (z-a) 0) (b-a)

theorem clippedAffineValue_bounds {a b : ℝ} (hab : a < b) (z : ℝ) :
    0 ≤ clippedAffineValue a b z ∧ clippedAffineValue a b z ≤ b-a :=
  ⟨le_min (le_max_right _ _) (sub_pos.mpr hab).le, min_le_right _ _⟩

/-- The normalized candidate has global diameter at most one, including null inputs. -/
def clippedAffineStatistic (a b : ℝ) (hab : a < b) : UnitDiameterStatistic ℝ ℝ where
  toFun z := clippedAffineValue a b z / (b-a)
  measurable_toFun := by unfold clippedAffineValue; fun_prop
  diameter_le := by
    intro x y
    have hbnd z : 0 ≤ clippedAffineValue a b z / (b-a) ∧
        clippedAffineValue a b z / (b-a) ≤ 1 :=
      ⟨div_nonneg (clippedAffineValue_bounds hab z).1 (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (clippedAffineValue_bounds hab z).2⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hbnd x).1, (hbnd x).2, (hbnd y).1, (hbnd y).2]

omit [IsProbabilityMeasure μ] in
/-- Normalization divides the actual score covariance by the threshold width. -/
theorem clippedAffineStatistic_covariance (S : X → ℝ) (hS : Measurable S)
    {a b : ℝ} (hab : a < b) :
    (∫ x, S x * ((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ) =
      (∫ x, S x * clippedAffineValue a b (S x) ∂μ) / (b-a) := by
  change (∫ x, S x * (clippedAffineValue a b (S x) / (b-a)) ∂μ) = _
  simp only [← mul_div_assoc]
  exact integral_div _ _

omit [IsProbabilityMeasure μ] in
/-- The actual normalized candidate has exactly the manuscript quotient. -/
theorem clippedAffineStatistic_objective (S : X → ℝ) (hS : Measurable S)
    {a b : ℝ} (hab : a < b) (β : ℝ) :
    scalarVarianceObjective μ S ((clippedAffineStatistic a b hab).comap S hS).toFun β =
      (β * variance (fun x => clippedAffineValue a b (S x)) μ + (1-β)*(b-a)^2/2) /
        (∫ x, S x * clippedAffineValue a b (S x) ∂μ)^2 := by
  unfold scalarVarianceObjective
  rw [clippedAffineStatistic_covariance S hS hab]
  have hv : variance ((clippedAffineStatistic a b hab).comap S hS).toFun μ =
      ((b-a)⁻¹)^2 * variance (fun x => clippedAffineValue a b (S x)) μ := by
    change variance (fun x => clippedAffineValue a b (S x) / (b-a)) μ = _
    simp only [div_eq_mul_inv]
    rw [variance_mul_const]
    exact mul_comm _ _
  rw [hv]
  by_cases hc : (∫ x, S x * clippedAffineValue a b (S x) ∂μ) = 0
  · simp [hc]
  · field_simp [(sub_pos.mpr hab).ne', hc]

/-- Every admissible threshold pair gives an upper bound on the actual constant.
The reverse infimum inequality still requires the clipped-affine reduction. -/
theorem scalar_unifiedConstant_le_clippedAffine (s : Score μ 1)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) {a b : ℝ} (hab : a < b)
    (hc : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x *
      clippedAffineValue a b (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x) ∂μ) ≠ 0) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ ≤
      ENNReal.ofReal ((β * variance (fun x => clippedAffineValue a b (S x)) μ + (1-β)*(b-a)^2/2) /
        (∫ x, S x * clippedAffineValue a b (S x) ∂μ)^2) := by
  let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hS : Measurable S := measurable_directionalScore s _
  have hn : (∫ x, S x * ((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ) ≠ 0 := by
    rw [clippedAffineStatistic_covariance S hS hab]
    exact div_ne_zero hc (sub_pos.mpr hab).ne'
  have h := unifiedEfficiencyConstant_le_scalarVarianceObjective s
    ((clippedAffineStatistic a b hab).comap S hS) hb0 hb1 hn
  rwa [clippedAffineStatistic_objective S hS hab] at h

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- The normalized threshold statistic is the interval projection of an affine
function, with positive slope. -/
theorem clippedAffineStatistic_eq_projection {a b : ℝ} (hab : a < b) (z : ℝ) :
    (clippedAffineStatistic a b hab).toFun z =
      min (max (-a / (b-a) + (b-a)⁻¹ * z) 0) 1 := by
  change min (max (z-a) 0) (b-a) / (b-a) = _
  rw [← min_div_div_right (sub_pos.mpr hab).le,
    ← max_div_div_right (sub_pos.mpr hab).le]
  simp only [zero_div, div_self (sub_pos.mpr hab).ne']
  congr 2
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A calibrated clipped candidate improves the scalar objective of every
[0,1]-valued statistic with the same two moments. Calibration is explicit;
existence of a calibrating pair is a separate obligation. -/
theorem clippedAffineStatistic_objective_le (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (Φ : UnitDiameterStatistic X ℝ)
    {a b β : ℝ} (hab : a < b) (hβ : 0 ≤ β)
    (hΦ : ∀ᵐ x ∂μ, 0 ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1)
    (hmean : (∫ x, Φ.toFun x ∂μ) =
      ∫ x, ((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ)
    (hcross : (∫ x, S x * Φ.toFun x ∂μ) =
      ∫ x, S x * ((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ) :
    scalarVarianceObjective μ S ((clippedAffineStatistic a b hab).comap S hS).toFun β ≤
      scalarVarianceObjective μ S Φ.toFun β := by
  let Ψ := (clippedAffineStatistic a b hab).comap S hS
  have hproj : ∀ᵐ x ∂μ, Ψ.toFun x =
      min (max (-a / (b-a) + (b-a)⁻¹ * S x) 0) 1 :=
    Filter.Eventually.of_forall fun x => clippedAffineStatistic_eq_projection hab (S x)
  have hv := intervalProjection_variance_min hSLp (Φ.memLp μ 2) (Ψ.memLp μ 2)
    (by norm_num : (0 : ℝ) ≤ 1) hΦ hproj hmean hcross
  unfold scalarVarianceObjective
  rw [hcross]
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hv hβ) le_rfl)
    (sq_nonneg _)

end FormalDP


end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FormalDP

/-- Threshold statistic with midpoint value at the threshold. This convention
also handles atoms at the threshold in finite-slope limits. -/
def thresholdStatistic (c : ℝ) : UnitDiameterStatistic ℝ ℝ where
  toFun z := halfSign (z-c) + 1/2
  measurable_toFun := (measurable_halfSign.comp (measurable_id.sub_const c)).add_const _
  diameter_le := by
    intro x y
    rw [Real.norm_eq_abs, abs_le]
    have hx := abs_le.mp (halfSign_abs_le (x-c))
    have hy := abs_le.mp (halfSign_abs_le (y-c))
    constructor <;> linarith

theorem thresholdStatistic_bounds (c z : ℝ) :
    0 ≤ (thresholdStatistic c).toFun z ∧ (thresholdStatistic c).toFun z ≤ 1 := by
  have hh := abs_le.mp (halfSign_abs_le (z-c))
  constructor <;> dsimp [thresholdStatistic] <;> linarith

theorem clippedAffineStatistic_bounds {a b : ℝ} (hab : a < b) (z : ℝ) :
    0 ≤ (clippedAffineStatistic a b hab).toFun z ∧
      (clippedAffineStatistic a b hab).toFun z ≤ 1 :=
  ⟨div_nonneg (clippedAffineValue_bounds hab z).1 (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (clippedAffineValue_bounds hab z).2⟩

/-- Positive, vanishing widths approximate the discontinuous threshold at every
input, including equality with the threshold. No atom-free assumption is used. -/
theorem clippedAffineStatistic_tendsto_threshold {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) (c z : ℝ) :
    Tendsto (fun n => (clippedAffineStatistic (c-r n) (c+r n) (by linarith [hr n])).toFun z)
      atTop (𝓝 ((thresholdStatistic c).toFun z)) := by
  rcases lt_trichotomy z c with hz | rfl | hz
  · have he := ht.eventually (gt_mem_nhds (sub_pos.mpr hz))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have ha : z - (c-r n) ≤ 0 := by linarith
    have hd : 0 ≤ c+r n-(c-r n) := by linarith [hr n]
    simp only [clippedAffineStatistic, clippedAffineValue, max_eq_right ha,
      min_eq_left hd, zero_div, thresholdStatistic, halfSign, Real.sign_of_neg (sub_neg.mpr hz)]
    norm_num
  · apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    have he : z - (z-r n) = r n := by ring
    have hd : z+r n-(z-r n) = 2*r n := by ring
    simp only [clippedAffineStatistic, clippedAffineValue, he, hd,
      max_eq_left (hr n).le, min_eq_left (by linarith [hr n] : r n ≤ 2*r n),
      thresholdStatistic, sub_self, halfSign, Real.sign_zero, zero_div, zero_add]
    field_simp [(hr n).ne']
  · have he := ht.eventually (gt_mem_nhds (sub_pos.mpr hz))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have ha : 0 ≤ z - (c-r n) := by linarith [hr n]
    have hb : c+r n-(c-r n) ≤ z-(c-r n) := by linarith
    have hd : c+r n-(c-r n) ≠ 0 := by linarith [hr n]
    simp only [clippedAffineStatistic, clippedAffineValue, max_eq_left ha,
      min_eq_right hb, div_self hd, thresholdStatistic, halfSign, Real.sign_of_pos (sub_pos.mpr hz)]
    norm_num

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Vanishing positive widths preserve the complete scalar quotient in the
limit, and the approximating covariances are eventually nonzero. -/
theorem clippedAffineStatistic_objective_tendsto_threshold (S : X → ℝ)
    (hS : Measurable S) (hSi : Integrable S μ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) (c β : ℝ)
    (hc : (∫ x, S x * ((thresholdStatistic c).comap S hS).toFun x ∂μ) ≠ 0) :
    let Φ := fun n => (clippedAffineStatistic (c-r n) (c+r n)
      (by linarith [hr n])).comap S hS
    (∀ᶠ n in atTop, (∫ x, S x * (Φ n).toFun x ∂μ) ≠ 0) ∧
    Tendsto (fun n => scalarVarianceObjective μ S (Φ n).toFun β) atTop
      (𝓝 (scalarVarianceObjective μ S ((thresholdStatistic c).comap S hS).toFun β)) := by
  let Φ := fun n => (clippedAffineStatistic (c-r n) (c+r n)
    (by linarith [hr n])).comap S hS
  have hΦ n : ∀ᵐ x ∂μ, 0 ≤ (Φ n).toFun x ∧ (Φ n).toFun x ≤ 1 :=
    Eventually.of_forall fun x => clippedAffineStatistic_bounds (by linarith [hr n] : c-r n < c+r n) (S x)
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => (Φ n).toFun x) atTop
      (𝓝 (((thresholdStatistic c).comap S hS).toFun x)) :=
    Eventually.of_forall fun x => clippedAffineStatistic_tendsto_threshold hr ht c (S x)
  obtain ⟨_, hcross, hvar⟩ := unitIntervalStatistic_moments_tendsto Φ
    ((thresholdStatistic c).comap S hS) S hSi hΦ hp
  refine ⟨hcross.eventually (eventually_ne_nhds hc), ?_⟩
  exact ((tendsto_const_nhds.mul hvar).add tendsto_const_nhds).div
    (hcross.pow 2) (pow_ne_zero 2 hc)

/-- The two-threshold infimum in `eq:trans-scalar-clipping`. Every threshold
pair with zero score covariance is omitted. -/
def clippedAffineInfimum (μ : Measure X) (S : X → ℝ) (β : ℝ) : ℝ≥0∞ :=
  ⨅ a : ℝ, ⨅ b : ℝ, ⨅ (_ : a < b),
    ⨅ (_ : (∫ x, S x * clippedAffineValue a b (S x) ∂μ) ≠ 0),
      ENNReal.ofReal ((β * variance (fun x => clippedAffineValue a b (S x)) μ +
        (1-β)*(b-a)^2/2) / (∫ x, S x * clippedAffineValue a b (S x) ∂μ)^2)

/-- Infinite-slope threshold candidates do not lower the two-threshold
infimum: finite positive widths already approximate their objective values. -/
theorem clippedAffineInfimum_le_threshold (S : X → ℝ) (hS : Measurable S)
    (hSi : Integrable S μ) (c β : ℝ)
    (hc : (∫ x, S x * ((thresholdStatistic c).comap S hS).toFun x ∂μ) ≠ 0) :
    clippedAffineInfimum μ S β ≤
      ENNReal.ofReal (scalarVarianceObjective μ S ((thresholdStatistic c).comap S hS).toFun β) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := by intro n; dsimp [r]; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Φ := fun n => (clippedAffineStatistic (c-r n) (c+r n)
    (by linarith [hr n])).comap S hS
  obtain ⟨hne, hlim⟩ := clippedAffineStatistic_objective_tendsto_threshold S hS hSi hr ht c β hc
  apply ge_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)
  filter_upwards [hne] with n hn
  have hab : c-r n < c+r n := by linarith [hr n]
  have hraw : (∫ x, S x * clippedAffineValue (c-r n) (c+r n) (S x) ∂μ) ≠ 0 := by
    intro hh
    apply hn
    rw [clippedAffineStatistic_covariance S hS hab, hh, zero_div]
  unfold clippedAffineInfimum
  apply iInf_le_of_le (c-r n)
  apply iInf_le_of_le (c+r n)
  apply iInf_le_of_le hab
  apply iInf_le_of_le hraw
  simp only [Function.comp_apply]
  rw [clippedAffineStatistic_objective S hS hab]

/-- The candidate upper-bound direction of the clipping formula, now for the
entire threshold infimum rather than one selected pair. -/
theorem scalar_unifiedConstant_le_clippedAffineInfimum (s : Score μ 1)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ ≤
      clippedAffineInfimum μ S β := by
  apply le_iInf; intro a
  apply le_iInf; intro b
  apply le_iInf; intro hab
  apply le_iInf; intro hc
  exact scalar_unifiedConstant_le_clippedAffine s hb0 hb1 hab hc

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FormalDP

/-- A threshold with an arbitrary prescribed value at its atom. -/
def thresholdValueWithTie (c : ℝ) (q : Set.Icc (0 : ℝ) 1) (z : ℝ) : ℝ :=
  if z < c then 0 else if c < z then 1 else q

theorem thresholdValueWithTie_bounds (c : ℝ) (q : Set.Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ thresholdValueWithTie c q z ∧ thresholdValueWithTie c q z ≤ 1 := by
  unfold thresholdValueWithTie
  split_ifs <;> first | exact q.property | norm_num

/-- All atom values in [0,1] preserve the global diameter-one constraint. -/
def thresholdStatisticWithTie (c : ℝ) (q : Set.Icc (0 : ℝ) 1) : UnitDiameterStatistic ℝ ℝ where
  toFun := thresholdValueWithTie c q
  measurable_toFun := by
    unfold thresholdValueWithTie
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  diameter_le := by
    intro x y
    rw [Real.norm_eq_abs, abs_le]
    have hx := thresholdValueWithTie_bounds c q x
    have hy := thresholdValueWithTie_bounds c q y
    constructor <;> linarith

/-- Asymmetric shrinking intervals realize every prescribed value at an atom.
The lower and upper endpoints are c-q*r and c+(1-q)*r. -/
theorem clippedAffineStatistic_tendsto_thresholdWithTie {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (c : ℝ) (q : Set.Icc (0 : ℝ) 1) (z : ℝ) :
    Tendsto (fun n => (clippedAffineStatistic (c-q*r n) (c-q*r n+r n)
      (by linarith [hr n])).toFun z) atTop
      (𝓝 ((thresholdStatisticWithTie c q).toFun z)) := by
  have hq0 := q.property.1
  have hq1 := q.property.2
  rcases lt_trichotomy z c with hz | rfl | hz
  · have he := ht.eventually (gt_mem_nhds (sub_pos.mpr hz))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have ha : z - (c-q*r n) ≤ 0 := by nlinarith [hr n]
    have hd : 0 ≤ c-q*r n+r n-(c-q*r n) := by linarith [hr n]
    simp only [thresholdStatisticWithTie, thresholdValueWithTie, ite_eq_left hz,
      clippedAffineStatistic, clippedAffineValue, max_eq_right ha, min_eq_left hd, zero_div]
  · apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    have he : z-(z-q*r n) = q*r n := by ring
    have hd : z-q*r n+r n-(z-q*r n) = r n := by ring
    have hqlo : 0 ≤ (q : ℝ)*r n := mul_nonneg hq0 (hr n).le
    have hqhi : (q : ℝ)*r n ≤ r n := by nlinarith [hr n]
    simp only [thresholdStatisticWithTie, thresholdValueWithTie, lt_self_iff_false, if_false,
      clippedAffineStatistic, clippedAffineValue, he, hd, max_eq_left hqlo,
      min_eq_left hqhi, mul_div_cancel_right₀ _ (hr n).ne']
  · have he := ht.eventually (gt_mem_nhds (sub_pos.mpr hz))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have ha : 0 ≤ z - (c-q*r n) := by nlinarith [hr n]
    have hb : c-q*r n+r n-(c-q*r n) ≤ z-(c-q*r n) := by nlinarith [hr n]
    have hd : c-q*r n+r n-(c-q*r n) ≠ 0 := by linarith [hr n]
    simp only [thresholdStatisticWithTie, thresholdValueWithTie, ite_eq_right (not_lt.mpr hz.le),
      ite_eq_left hz, clippedAffineStatistic, clippedAffineValue, max_eq_left ha,
      min_eq_right hb, div_self hd]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- With arbitrary atom values, asymmetric finite-width candidates have
nonzero covariance eventually and converge in the full scalar objective. -/
theorem clippedAffineStatistic_objective_tendsto_thresholdWithTie (S : X → ℝ)
    (hS : Measurable S) (hSi : Integrable S μ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (c β : ℝ) (q : Set.Icc (0 : ℝ) 1)
    (hc : (∫ x, S x * ((thresholdStatisticWithTie c q).comap S hS).toFun x ∂μ) ≠ 0) :
    let Φ := fun n => (clippedAffineStatistic (c-q*r n) (c-q*r n+r n)
      (by linarith [hr n])).comap S hS
    (∀ᶠ n in atTop, (∫ x, S x * (Φ n).toFun x ∂μ) ≠ 0) ∧
    Tendsto (fun n => scalarVarianceObjective μ S (Φ n).toFun β) atTop
      (𝓝 (scalarVarianceObjective μ S ((thresholdStatisticWithTie c q).comap S hS).toFun β)) := by
  let Φ := fun n => (clippedAffineStatistic (c-q*r n) (c-q*r n+r n)
    (by linarith [hr n])).comap S hS
  have hΦ n : ∀ᵐ x ∂μ, 0 ≤ (Φ n).toFun x ∧ (Φ n).toFun x ≤ 1 :=
    Eventually.of_forall fun x => clippedAffineStatistic_bounds
      (by linarith [hr n] : c-q*r n < c-q*r n+r n) (S x)
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => (Φ n).toFun x) atTop
      (𝓝 (((thresholdStatisticWithTie c q).comap S hS).toFun x)) :=
    Eventually.of_forall fun x => clippedAffineStatistic_tendsto_thresholdWithTie hr ht c q (S x)
  obtain ⟨_, hcross, hvar⟩ := unitIntervalStatistic_moments_tendsto Φ
    ((thresholdStatisticWithTie c q).comap S hS) S hSi hΦ hp
  refine ⟨hcross.eventually (eventually_ne_nhds hc), ?_⟩
  exact ((tendsto_const_nhds.mul hvar).add tendsto_const_nhds).div
    (hcross.pow 2) (pow_ne_zero 2 hc)

/-- Adding arbitrary atomic tie values to infinite-slope threshold candidates
does not lower the finite two-threshold infimum. -/
theorem clippedAffineInfimum_le_thresholdWithTie (S : X → ℝ) (hS : Measurable S)
    (hSi : Integrable S μ) (c β : ℝ) (q : Set.Icc (0 : ℝ) 1)
    (hc : (∫ x, S x * ((thresholdStatisticWithTie c q).comap S hS).toFun x ∂μ) ≠ 0) :
    clippedAffineInfimum μ S β ≤
      ENNReal.ofReal (scalarVarianceObjective μ S
        ((thresholdStatisticWithTie c q).comap S hS).toFun β) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := by intro n; dsimp [r]; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hne, hlim⟩ := clippedAffineStatistic_objective_tendsto_thresholdWithTie
    S hS hSi hr ht c β q hc
  apply ge_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)
  filter_upwards [hne] with n hn
  have hab : c-q*r n < c-q*r n+r n := by linarith [hr n]
  have hraw : (∫ x, S x * clippedAffineValue (c-q*r n) (c-q*r n+r n) (S x) ∂μ) ≠ 0 := by
    intro hh
    apply hn
    rw [clippedAffineStatistic_covariance S hS hab, hh, zero_div]
  unfold clippedAffineInfimum
  apply iInf_le_of_le (c-q*r n)
  apply iInf_le_of_le (c-q*r n+r n)
  apply iInf_le_of_le hab
  apply iInf_le_of_le hraw
  simp only [Function.comp_apply]
  rw [clippedAffineStatistic_objective S hS hab]

end FormalDP
end
