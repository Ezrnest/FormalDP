import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.ClippingCandidates

/-! # Reductions / Scalar / Clipping -/


noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Actual finite thresholds can simultaneously be close to the jump location
and approximate its objective, for every prescribed value at the jump atom. -/
theorem exists_clippedAffine_near_thresholdWithTie (S : X → ℝ) (hS : Measurable S)
    (hSi : Integrable S μ) (c β : ℝ) (q : Set.Icc (0 : ℝ) 1)
    (hc : (∫ x, S x * ((thresholdStatisticWithTie c q).comap S hS).toFun x ∂μ) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, a < b ∧ c-ε < a ∧ b < c+ε ∧
      (∫ x, S x * clippedAffineValue a b (S x) ∂μ) ≠ 0 ∧
      (β * variance (fun x => clippedAffineValue a b (S x)) μ + (1-β)*(b-a)^2/2) /
        (∫ x, S x * clippedAffineValue a b (S x) ∂μ)^2 <
      scalarVarianceObjective μ S ((thresholdStatisticWithTie c q).comap S hS).toFun β + ε := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := by intro n; dsimp [r]; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hne, hlim⟩ := clippedAffineStatistic_objective_tendsto_thresholdWithTie
    S hS hSi hr ht c β q hc
  have hnear := ht.eventually (gt_mem_nhds hε)
  have hobj := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨n, hn, hnr, hno⟩ := (hne.and (hnear.and hobj)).exists
  have hq0 := q.property.1
  have hq1 := q.property.2
  have hab : c-q*r n < c-q*r n+r n := by linarith [hr n]
  refine ⟨c-q*r n, c-q*r n+r n, hab, ?_, ?_, ?_, ?_⟩
  · nlinarith [hr n]
  · nlinarith [hr n]
  · intro hz
    apply hn
    rw [clippedAffineStatistic_covariance S hS hab, hz, zero_div]
  · rwa [clippedAffineStatistic_objective S hS hab] at hno

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- Positive affine projection written as the manuscript's actual normalized
two-threshold statistic. The threshold width is the reciprocal slope. -/
theorem clippedAffineStatistic_eq_unitClip (α γ : ℝ) (hγ : 0 < γ) (z : ℝ) :
    (clippedAffineStatistic (-α/γ) (-α/γ+γ⁻¹) (by linarith [inv_pos.mpr hγ])).toFun z =
      unitClip (α+γ*z) := by
  rw [clippedAffineStatistic_eq_projection]
  have hd : -α/γ+γ⁻¹-(-α/γ) = γ⁻¹ := by ring
  rw [hd, inv_inv]
  unfold unitClip
  congr 2
  field_simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Strictly interior feasible statistics admit actual finite clipping
thresholds preserving both moments and weakly reducing variance. This is an
existence conclusion, not a calibration assumption. -/
theorem exists_clippedAffine_matching_moments (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) (Φ : UnitDiameterStatistic X ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hinterior : ∀ᵐ x ∂μ, δ ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1-δ)
    (hcross : 0 < ∫ x, S x*Φ.toFun x ∂μ) :
    ∃ a b : ℝ, ∃ hab : a < b,
      (∫ x, ((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ) = (∫ x, Φ.toFun x ∂μ) ∧
      (∫ x, S x*((clippedAffineStatistic a b hab).comap S hS).toFun x ∂μ) =
        (∫ x, S x*Φ.toFun x ∂μ) ∧
      variance ((clippedAffineStatistic a b hab).comap S hS).toFun μ ≤ variance Φ.toFun μ := by
  obtain ⟨α, γ, hγ, hm, hc, hv⟩ := exists_positive_unitClip_matching_moments
    hSLp (Φ.memLp μ 2) hzero habs hδ hinterior hcross
  have hab : -α/γ < -α/γ+γ⁻¹ := by linarith [inv_pos.mpr hγ]
  refine ⟨-α/γ, -α/γ+γ⁻¹, hab, ?_⟩
  have he : ((clippedAffineStatistic (-α/γ) (-α/γ+γ⁻¹) hab).comap S hS).toFun =
      (fun x => unitClip (α+γ*S x)) := by
    funext x
    exact clippedAffineStatistic_eq_unitClip α γ hγ (S x)
  rw [he]
  exact ⟨hm, hc, hv⟩

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Scalar affine changes with contraction factor at most one preserve the
pointwise global diameter bound. -/
def affineScalarStatistic (Φ : UnitDiameterStatistic X ℝ) (a b : ℝ) (ha : |a| ≤ 1) :
    UnitDiameterStatistic X ℝ where
  toFun x := a*Φ.toFun x+b
  measurable_toFun := (Φ.measurable_toFun.const_mul a).add_const b
  diameter_le := by
    intro x y
    have he : a*Φ.toFun x+b-(a*Φ.toFun y+b) = a*(Φ.toFun x-Φ.toFun y) := by ring
    rw [he, norm_mul, Real.norm_eq_abs a]
    exact (mul_le_mul ha (Φ.diameter_le x y) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

/-- Affine transformations multiply score covariance by their slope. -/
theorem affineScalarStatistic_cross (S : X → ℝ) (hS : MemLp S 2 μ)
    (hzero : (∫ x, S x ∂μ) = 0) (Φ : UnitDiameterStatistic X ℝ)
    (a b : ℝ) (ha : |a| ≤ 1) :
    (∫ x, S x*(affineScalarStatistic Φ a b ha).toFun x ∂μ) =
      a*(∫ x, S x*Φ.toFun x ∂μ) := by
  have hprod : Integrable (fun x => S x*Φ.toFun x) μ :=
    memLp_one_iff_integrable.mp ((Φ.memLp μ 2).mul hS)
  have he : (fun x => S x*(affineScalarStatistic Φ a b ha).toFun x) =
      (fun x => a*(S x*Φ.toFun x)+b*S x) := by funext x; dsimp [affineScalarStatistic]; ring
  rw [he, integral_add (hprod.const_mul a) ((hS.integrable (by norm_num)).const_mul b),
    integral_const_mul, integral_const_mul, hzero]
  ring

theorem affineScalarStatistic_variance (Φ : UnitDiameterStatistic X ℝ)
    (a b : ℝ) (ha : |a| ≤ 1) :
    variance (affineScalarStatistic Φ a b ha).toFun μ = a^2*variance Φ.toFun μ := by
  change variance (fun x => a*Φ.toFun x+b) μ = _
  rw [variance_add_const (Φ.measurable_toFun.const_mul a).aestronglyMeasurable,
    variance_const_mul]

/-- Translation and, if needed, reflection normalize the entire admissible
class to [0,1] with positive covariance, preserving every scalar objective. -/
theorem exists_positive_unitInterval_statistic (S : X → ℝ) (hS : MemLp S 2 μ)
    (hzero : (∫ x, S x ∂μ) = 0) (Φ : UnitDiameterStatistic X ℝ)
    (hc : (∫ x, S x*Φ.toFun x ∂μ) ≠ 0) :
    ∃ Ψ : UnitDiameterStatistic X ℝ,
      (∀ x, 0 ≤ Ψ.toFun x ∧ Ψ.toFun x ≤ 1) ∧
      (0 < ∫ x, S x*Ψ.toFun x ∂μ) ∧
      ∀ β : ℝ, scalarVarianceObjective μ S Ψ.toFun β = scalarVarianceObjective μ S Φ.toFun β := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨c, hcenter⟩ := exists_scalar_center Φ.diameter_le
  by_cases hp : 0 < ∫ x, S x*Φ.toFun x ∂μ
  · let Ψ := affineScalarStatistic Φ 1 (1/2-c) (by norm_num)
    refine ⟨Ψ, ?_, ?_, ?_⟩
    · intro x
      have hh := abs_le.mp (hcenter x)
      change 0 ≤ 1*Φ.toFun x+(1/2-c) ∧ 1*Φ.toFun x+(1/2-c) ≤ 1
      constructor <;> linarith
    · simpa only [Ψ, affineScalarStatistic_cross S hS hzero, one_mul] using hp
    · intro β
      unfold scalarVarianceObjective
      rw [show Ψ = affineScalarStatistic Φ 1 (1/2-c) (by norm_num) from rfl,
        affineScalarStatistic_cross S hS hzero, affineScalarStatistic_variance]
      simp
  · have hn : (∫ x, S x*Φ.toFun x ∂μ) < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
    let Ψ := affineScalarStatistic Φ (-1) (1/2+c) (by norm_num)
    refine ⟨Ψ, ?_, ?_, ?_⟩
    · intro x
      have hh := abs_le.mp (hcenter x)
      change 0 ≤ -1*Φ.toFun x+(1/2+c) ∧ -1*Φ.toFun x+(1/2+c) ≤ 1
      constructor <;> linarith
    · change 0 < ∫ x, S x*(affineScalarStatistic Φ (-1) (1/2+c) _).toFun x ∂μ
      rw [affineScalarStatistic_cross S hS hzero]
      linarith
    · intro β
      unfold scalarVarianceObjective
      rw [show Ψ = affineScalarStatistic Φ (-1) (1/2+c) (by norm_num) from rfl,
        affineScalarStatistic_cross S hS hzero, affineScalarStatistic_variance]
      simp

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Mix a [0,1]-valued statistic with the midpoint, retaining a positive
fraction of its original score covariance. -/
def interiorScalarStatistic (Φ : UnitDiameterStatistic X ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1/2) : UnitDiameterStatistic X ℝ :=
  affineScalarStatistic Φ (1-2*δ) δ (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem interiorScalarStatistic_bounds (Φ : UnitDiameterStatistic X ℝ)
    (hΦ : ∀ x, 0 ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1/2) (x : X) :
    δ ≤ (interiorScalarStatistic Φ δ hδ0 hδ1).toFun x ∧
      (interiorScalarStatistic Φ δ hδ0 hδ1).toFun x ≤ 1-δ := by
  have hh := hΦ x
  change δ ≤ (1-2*δ)*Φ.toFun x+δ ∧ (1-2*δ)*Φ.toFun x+δ ≤ 1-δ
  constructor <;> nlinarith

/-- Interior mixing preserves positive cross moment at every positive mixing
level below one half, and recovers the original complete quotient in the limit. -/
theorem interiorScalarStatistic_objective_tendsto (S : X → ℝ) (hS : MemLp S 2 μ)
    (hzero : (∫ x, S x ∂μ) = 0) (Φ : UnitDiameterStatistic X ℝ)
    (hΦ : ∀ x, 0 ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1)
    (hc : 0 < ∫ x, S x*Φ.toFun x ∂μ) {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1/2)
    (hδ : Tendsto δ atTop (𝓝 0)) (β : ℝ) :
    let Ψ := fun n => interiorScalarStatistic Φ (δ n) (hδ0 n) (hδ1 n)
    (∀ n, 0 < ∫ x, S x*(Ψ n).toFun x ∂μ) ∧
    Tendsto (fun n => scalarVarianceObjective μ S (Ψ n).toFun β) atTop
      (𝓝 (scalarVarianceObjective μ S Φ.toFun β)) := by
  let Ψ := fun n => interiorScalarStatistic Φ (δ n) (hδ0 n) (hδ1 n)
  have hΨ n : ∀ x, δ n ≤ (Ψ n).toFun x ∧ (Ψ n).toFun x ≤ 1-δ n :=
    interiorScalarStatistic_bounds Φ hΦ (hδ0 n) (hδ1 n)
  have hbounds n : ∀ᵐ x ∂μ, 0 ≤ (Ψ n).toFun x ∧ (Ψ n).toFun x ≤ 1 :=
    Eventually.of_forall fun x => by have hh := hΨ n x; constructor <;> linarith [hδ0 n]
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => (Ψ n).toFun x) atTop (𝓝 (Φ.toFun x)) := by
    apply Eventually.of_forall
    intro x
    have hh : Tendsto (fun n => (1-2*δ n)*Φ.toFun x+δ n) atTop
        (𝓝 ((1-2*0)*Φ.toFun x+0)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ)).mul_const (Φ.toFun x)).add hδ
    simpa only [Ψ, interiorScalarStatistic, affineScalarStatistic, mul_zero, sub_zero, one_mul, add_zero] using hh
  obtain ⟨_, hcross, hvar⟩ := unitIntervalStatistic_moments_tendsto Ψ Φ S
    (hS.integrable (by norm_num)) hbounds hp
  refine ⟨?_, ((tendsto_const_nhds.mul hvar).add tendsto_const_nhds).div (hcross.pow 2) (pow_ne_zero 2 hc.ne')⟩
  intro n
  change 0 < ∫ x, S x*(affineScalarStatistic Φ (1-2*δ n) (δ n) _).toFun x ∂μ
  rw [affineScalarStatistic_cross S hS hzero]
  exact mul_pos (by linarith [hδ1 n]) hc

/-- For a strictly interior statistic, the calibrated finite clipping
candidate proves the required reverse variational inequality. -/
theorem clippedAffineInfimum_le_of_interior (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) (Φ : UnitDiameterStatistic X ℝ)
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β)
    (hinterior : ∀ᵐ x ∂μ, δ ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1-δ)
    (hcross : 0 < ∫ x, S x*Φ.toFun x ∂μ) :
    clippedAffineInfimum μ S β ≤ ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β) := by
  obtain ⟨a, b, hab, _, hc, hv⟩ := exists_clippedAffine_matching_moments
    S hS hSLp hzero habs Φ hδ hinterior hcross
  have hraw : (∫ x, S x*clippedAffineValue a b (S x) ∂μ) ≠ 0 := by
    intro hz
    rw [clippedAffineStatistic_covariance S hS hab, hz, zero_div] at hc
    exact hcross.ne' hc.symm
  unfold clippedAffineInfimum
  apply iInf_le_of_le a
  apply iInf_le_of_le b
  apply iInf_le_of_le hab
  apply iInf_le_of_le hraw
  rw [← clippedAffineStatistic_objective S hS hab]
  apply ENNReal.ofReal_le_ofReal
  unfold scalarVarianceObjective
  rw [hc]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hv hβ) le_rfl) (sq_nonneg _)

/-- Interior mixing removes all strict-range restrictions from the reverse
clipping inequality for positive-covariance [0,1]-valued statistics. -/
theorem clippedAffineInfimum_le_of_unitInterval (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (habs : 0 < ∫ x, |S x| ∂μ) (Φ : UnitDiameterStatistic X ℝ)
    (hΦ : ∀ x, 0 ≤ Φ.toFun x ∧ Φ.toFun x ≤ 1)
    (hc : 0 < ∫ x, S x*Φ.toFun x ∂μ) {β : ℝ} (hβ : 0 ≤ β) :
    clippedAffineInfimum μ S β ≤ ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β) := by
  let δ : ℕ → ℝ := fun n => (1 / ((n : ℝ)+1))/4
  have hδ0 : ∀ n, 0 < δ n := by intro n; dsimp [δ]; positivity
  have hδ1 : ∀ n, δ n < 1/2 := by
    intro n
    have hn : 0 < (n : ℝ)+1 := by positivity
    have hh : 1 / ((n : ℝ)+1) ≤ 1 := (div_le_one hn).mpr (by have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    dsimp [δ]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  obtain ⟨hpos, hlim⟩ := interiorScalarStatistic_objective_tendsto S hSLp hzero Φ hΦ hc hδ0 hδ1 hδ β
  apply ge_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)
  apply Eventually.of_forall
  intro n
  exact clippedAffineInfimum_le_of_interior S hS hSLp hzero habs
    (interiorScalarStatistic Φ (δ n) (hδ0 n) (hδ1 n)) (hδ0 n) hβ
    (Eventually.of_forall (interiorScalarStatistic_bounds Φ hΦ (hδ0 n) (hδ1 n))) (hpos n)

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every admissible scalar statistic is bounded below by the two-threshold
infimum. Translation, reflection and interior mixing handle the full class. -/
theorem clippedAffineInfimum_le_scalarVarianceObjective (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (hzero : (∫ x, S x ∂μ) = 0)
    (Φ : UnitDiameterStatistic X ℝ) (hc : (∫ x, S x*Φ.toFun x ∂μ) ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    clippedAffineInfimum μ S β ≤ ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β) := by
  have hb := abs_integral_mul_le_half_diameter (Φ.memLp μ 2) hSLp Φ.diameter_le hzero
  have habs : 0 < ∫ x, |S x| ∂μ := by have hh := abs_pos.mpr hc; linarith
  obtain ⟨Ψ, hΨ, hp, he⟩ := exists_positive_unitInterval_statistic S hSLp hzero Φ hc
  have hh := clippedAffineInfimum_le_of_unitInterval S hS hSLp hzero habs Ψ hΨ hp hβ
  rwa [he β] at hh

/-- Complete two-threshold reduction of the scalar variational problem,
with every zero-covariance candidate omitted on both sides. -/
theorem scalarVarianceObjective_iInf_eq_clippedAffine (S : X → ℝ) (hS : Measurable S)
    (hSLp : MemLp S 2 μ) (hzero : (∫ x, S x ∂μ) = 0) {β : ℝ} (hβ : 0 ≤ β) :
    (⨅ Φ : UnitDiameterStatistic X ℝ, ⨅ (_ : (∫ x, S x*Φ.toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β)) = clippedAffineInfimum μ S β := by
  apply le_antisymm
  · unfold clippedAffineInfimum
    apply le_iInf; intro a
    apply le_iInf; intro b
    apply le_iInf; intro hab
    apply le_iInf; intro hc
    let Φ := (clippedAffineStatistic a b hab).comap S hS
    have hΦ : (∫ x, S x*Φ.toFun x ∂μ) ≠ 0 := by
      rw [clippedAffineStatistic_covariance S hS hab]
      exact div_ne_zero hc (sub_pos.mpr hab).ne'
    apply iInf_le_of_le Φ
    apply iInf_le_of_le hΦ
    rw [clippedAffineStatistic_objective S hS hab]
  · apply le_iInf; intro Φ
    apply le_iInf; intro hc
    exact clippedAffineInfimum_le_scalarVarianceObjective S hS hSLp hzero Φ hc hβ

/-- The exact scalar clipping formula for the genuine unified information
constant. Manuscript: `prop:trans-scalar-clipping`, `eq:trans-scalar-clipping`.
No atom-free law, optimizer existence, or external multiplier is assumed. -/
theorem scalar_unifiedConstant_eq_clippedAffine (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ =
      clippedAffineInfimum μ S β := by
  rw [scalar_unifiedConstant_eq_iInf s hI hb0 hb1]
  apply scalarVarianceObjective_iInf_eq_clippedAffine _ (measurable_directionalScore s _) _ _ hb0
  · exact MemLp.ae_eq (directionalScore_ae_eq s _) (s.memLp.inner_const _)
  · rw [← integral_congr_ae (directionalScore_ae_eq s _)]
    exact score_mean_inner s _

/-- Scalar target derivative squared in the complete clipping formula. The
weight remains outside the infimum, including the zero-target case. -/
theorem scalar_targetConstant_eq_clippedAffine (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⟨hb0, hb1.le⟩ =
      ENNReal.ofReal (d^2) * clippedAffineInfimum μ S β := by
  rw [unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
    scalar_unifiedConstant_eq_clippedAffine s hI hb0 hb1]

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A scalar candidate's actual Euclidean information is positive definite
and its extended inverse loss is bounded by the scalar quotient. -/
theorem scalarEuclidean_loss_le_objective (s : Score μ 1) (Φ : UnitDiameterStatistic X ℝ)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1)
    (hc : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x * Φ.toFun x ∂μ) ≠ 0) :
    (unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩).PosDef ∧
      extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩) ≤
      ENNReal.ofReal (scalarVarianceObjective μ
        (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)) Φ.toFun β) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let J := unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩
  have hbound := scalarInformationRatio_le_euclidean s Φ ⟨hb0, hb1.le⟩ e
  have he : ⟪e, unifiedInformationOperator s Φ.euclidean ⟨hb0, hb1.le⟩ e⟫ = J 0 0 := by
    rw [← operatorMatrix_apply, unifiedInformationOperator_matrix]
  rw [he, scalarInformationRatio_eq_score_ratio] at hbound
  have hd := scalarVariance_denominator_pos (μ := μ) Φ hb0 hb1
  have hj : 0 < J 0 0 := (div_pos (sq_pos_of_ne_zero hc) hd).trans_le hbound
  have hmat : J = J 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    simp
  have hpos : J.PosDef := by rw [hmat]; exact Matrix.PosDef.one.smul hj
  refine ⟨hpos, ?_⟩
  change extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) J ≤ _
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hpos, finiteInverseLoss_fin_one]
  simp only [Matrix.one_apply_eq]
  apply ENNReal.ofReal_le_ofReal
  unfold scalarVarianceObjective
  apply (div_le_div_iff₀ hj (sq_pos_of_ne_zero hc)).mpr
  simpa only [one_mul, mul_comm] using (div_le_iff₀ hd).mp hbound

/-- Every minimizing threshold pair generates an actual optimal statistic.
This does not assert that the threshold infimum is attained for every score. -/
theorem scalar_clippedAffine_minimizer_attains (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) {a b : ℝ} (hab : a < b)
    (hc : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x *
      clippedAffineValue a b (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x) ∂μ) ≠ 0)
    (hmin : let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
      ENNReal.ofReal ((β * variance (fun x => clippedAffineValue a b (S x)) μ +
        (1-β)*(b-a)^2/2) / (∫ x, S x*clippedAffineValue a b (S x) ∂μ)^2) =
        clippedAffineInfimum μ S β) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    let Φ := (clippedAffineStatistic a b hab).comap S (measurable_directionalScore s _)
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩) =
      unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ := by
  let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hS : Measurable S := measurable_directionalScore s _
  let Φ := (clippedAffineStatistic a b hab).comap S hS
  have hΦ : (∫ x, S x*Φ.toFun x ∂μ) ≠ 0 := by
    rw [clippedAffineStatistic_covariance S hS hab]
    exact div_ne_zero hc (sub_pos.mpr hab).ne'
  obtain ⟨_, hl⟩ := scalarEuclidean_loss_le_objective s Φ hb0 hb1 hΦ
  apply le_antisymm
  · rw [scalar_unifiedConstant_eq_clippedAffine s hI hb0 hb1]
    calc
      _ ≤ ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β) := hl
      _ = _ := by rw [clippedAffineStatistic_objective S hS hab]; exact hmin
  · exact iInf_le (fun K : unifiedInformationRegion s ⟨hb0, hb1.le⟩ =>
      extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) K.val)
      ⟨unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩,
        subset_closure ⟨_, Φ.euclidean, rfl⟩⟩

/-- The same minimizing pair is optimal for every scalar target pullback weight. -/
theorem scalar_target_clippedAffine_minimizer_attains (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) {a b : ℝ} (hab : a < b)
    (hc : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x *
      clippedAffineValue a b (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x) ∂μ) ≠ 0)
    (hmin : let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
      ENNReal.ofReal ((β * variance (fun x => clippedAffineValue a b (S x)) μ +
        (1-β)*(b-a)^2/2) / (∫ x, S x*clippedAffineValue a b (S x) ∂μ)^2) =
        clippedAffineInfimum μ S β) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    let Φ := (clippedAffineStatistic a b hab).comap S (measurable_directionalScore s _)
    extendedInverseLoss (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (unifiedStatisticInformation s Φ.euclidean ⟨hb0, hb1.le⟩) =
      unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⟨hb0, hb1.le⟩ := by
  dsimp only
  rw [extendedInverseLoss_smul_weight _ _ (sq_nonneg d),
    unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
    scalar_clippedAffine_minimizer_attains s hI hb0 hb1 hab hc hmin]

end FormalDP
end
