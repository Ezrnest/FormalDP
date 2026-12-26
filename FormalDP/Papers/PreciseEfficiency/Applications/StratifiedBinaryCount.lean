import FormalDP.Statistics.Models.StratifiedBinaryGaussian
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelLattice

/-!
# Full-count geometry of the stratified binary experiment

Source: the arbitrary-mechanism converse for `thm:stratified-binary-efficiency`
in Section S9 of the DP supplement. The ambient space retains all `2m`
protected categories and its original zero-sum half-L¹ norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
namespace FormalDP
namespace StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

/-- The derivative of the full category-mass map, with opposite signs for
the two outcomes in each stratum. -/
def countSlice : E m →L[ℝ] CountChannelCentered (StratifiedBinaryRecord m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => ⟨fun x => if x.2 then D.weight x.1 * h x.1
      else -(D.weight x.1 * h x.1), by
        rw [Fintype.sum_prod_type]
        simp⟩
    map_add' := by
      intro h k
      apply Subtype.ext
      funext x
      change (if x.2 then D.weight x.1 * (h x.1 + k x.1)
        else -(D.weight x.1 * (h x.1 + k x.1))) =
        (if x.2 then D.weight x.1 * h x.1 else -(D.weight x.1 * h x.1)) +
        (if x.2 then D.weight x.1 * k x.1 else -(D.weight x.1 * k x.1))
      cases x.2 <;> simp <;> ring
    map_smul' := by
      intro c h
      apply Subtype.ext
      funext x
      change (if x.2 then D.weight x.1 * (c * h x.1)
        else -(D.weight x.1 * (c * h x.1))) =
        c * (if x.2 then D.weight x.1 * h x.1 else -(D.weight x.1 * h x.1))
      cases x.2 <;> simp <;> ring }

@[simp] theorem countSlice_apply (h : E m) (i : Fin m) (b : Bool) :
    (D.countSlice h).val (i,b) = if b then D.weight i * h i
      else -(D.weight i * h i) := rfl

/-- The original signed-count readout, defined on the entire count space. -/
def countReadout : CountChannelCentered (StratifiedBinaryRecord m) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i =>
      (x.val (i,true) - x.val (i,false)) / (2 * D.weight i))
    map_add' := by
      intro x y
      ext i
      change (x.val (i,true) + y.val (i,true) -
        (x.val (i,false) + y.val (i,false))) / (2 * D.weight i) = _
      simp only [PiLp.add_apply]
      ring
    map_smul' := by
      intro c x
      ext i
      change (c * x.val (i,true) - c * x.val (i,false)) / (2 * D.weight i) =
        c * ((x.val (i,true) - x.val (i,false)) / (2 * D.weight i))
      ring }

@[simp] theorem countReadout_apply
    (x : CountChannelCentered (StratifiedBinaryRecord m)) (i : Fin m) :
    D.countReadout x i = (x.val (i,true) - x.val (i,false)) / (2 * D.weight i) := rfl

theorem countSlice_matrix (h : E m) :
    (D.countSlice h).val = D.massDerivativeMatrix *ᵥ h := by
  funext x
  rcases x with ⟨i,b⟩
  rw [countSlice_apply, D.massDerivativeMatrix_mulVec]

theorem countReadout_matrix (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    D.countReadout x = WithLp.toLp 2 (D.signedReadoutMatrix *ᵥ x.val) := by
  ext i
  exact (D.signedReadoutMatrix_mulVec x.val i).symm

/-- The readout is an exact left inverse, with no loss of parameter directions. -/
@[simp] theorem countReadout_countSlice (h : E m) :
    D.countReadout (D.countSlice h) = h := by
  ext i
  simp only [countReadout_apply, countSlice_apply, Bool.false_eq_true, ↓reduceIte]
  field_simp [(D.positive i).ne']
  ring

theorem countSlice_norm (h : E m) :
    ‖D.countSlice h‖ = weightedCoordinateNorm D.weight h := by
  change (1/2 : ℝ) * ∑ x : StratifiedBinaryRecord m, |(D.countSlice h).val x| = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, countSlice_apply, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_mul,
    abs_of_pos (D.positive _), weightedCoordinateNorm]
  rw [Finset.sum_add_distrib]
  ring

theorem countSlice_dist (h k : E m) :
    dist (D.countSlice h) (D.countSlice k) = weightedCoordinateNorm D.weight (h-k) := by
  rw [dist_eq_norm, ← map_sub, D.countSlice_norm]

/-- Half-L¹ count distance contracts to the exact weighted parameter norm. -/
theorem countReadout_weightedNorm_le
    (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    weightedCoordinateNorm D.weight (D.countReadout x) ≤ ‖x‖ := by
  change (∑ i, D.weight i * |D.countReadout x i|) ≤
    (1/2 : ℝ) * ∑ a : StratifiedBinaryRecord m, |x.val a|
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [countReadout_apply, abs_div, abs_of_pos (mul_pos (by norm_num) (D.positive i))]
  have he : D.weight i * (|x.val (i,true) - x.val (i,false)| / (2 * D.weight i)) =
      (1/2 : ℝ) * |x.val (i,true) - x.val (i,false)| := by
    field_simp [(D.positive i).ne']
  rw [he, Fintype.sum_bool]
  have h := abs_sub (x.val (i,true)) (x.val (i,false))
  linarith

/-- The same slice in ordinary L¹ coordinates is isometric. -/
def profileCountSlice : CoordinateL1 m →L[ℝ] CountChannelCentered (StratifiedBinaryRecord m) :=
  D.countSlice.comp (weightedL1CoordinateEquiv D.weight D.positive).symm.toContinuousLinearMap

/-- The ambient count readout into the ordinary L¹ profile space. -/
def profileCountReadout : CountChannelCentered (StratifiedBinaryRecord m) →L[ℝ] CoordinateL1 m :=
  (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap.comp D.countReadout

theorem profileCountSlice_norm (z : CoordinateL1 m) : ‖D.profileCountSlice z‖ = ‖z‖ := by
  change ‖D.countSlice ((weightedL1CoordinateEquiv D.weight D.positive).symm z)‖ = ‖z‖
  rw [D.countSlice_norm, ← weightedL1CoordinateEquiv_norm D.weight D.positive,
    ContinuousLinearEquiv.apply_symm_apply]

theorem profileCountSlice_isometry : Isometry D.profileCountSlice := by
  apply AddMonoidHomClass.isometry_of_norm
  exact D.profileCountSlice_norm

theorem profileCountReadout_norm_le
    (x : CountChannelCentered (StratifiedBinaryRecord m)) : ‖D.profileCountReadout x‖ ≤ ‖x‖ := by
  change ‖weightedL1CoordinateEquiv D.weight D.positive (D.countReadout x)‖ ≤ ‖x‖
  rw [weightedL1CoordinateEquiv_norm]
  exact D.countReadout_weightedNorm_le x

theorem profileCountReadout_lipschitz : LipschitzWith 1 D.profileCountReadout := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using
    D.profileCountReadout_norm_le (x-y)

@[simp] theorem profileCountReadout_profileCountSlice (z : CoordinateL1 m) :
    D.profileCountReadout (D.profileCountSlice z) = z := by
  simp [profileCountReadout, profileCountSlice]

/-- The full residual projection. Its range retains the random stratum-count
directions that are absent from the parameter slice. -/
def countResidual : CountChannelCentered (StratifiedBinaryRecord m) →L[ℝ]
    CountChannelCentered (StratifiedBinaryRecord m) :=
  ContinuousLinearMap.id ℝ _ - D.countSlice.comp D.countReadout

theorem countResidual_apply (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    D.countResidual x = x - D.countSlice (D.countReadout x) := rfl

@[simp] theorem countReadout_countResidual
    (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    D.countReadout (D.countResidual x) = 0 := by
  rw [countResidual_apply, map_sub, D.countReadout_countSlice, sub_self]

@[simp] theorem countResidual_countSlice (h : E m) :
    D.countResidual (D.countSlice h) = 0 := by
  rw [countResidual_apply, D.countReadout_countSlice, sub_self]

@[simp] theorem countResidual_idempotent
    (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    D.countResidual (D.countResidual x) = D.countResidual x := by
  rw [countResidual_apply, D.countReadout_countResidual, map_zero, sub_zero]

theorem countSlice_add_residual (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    D.countSlice (D.countReadout x) + D.countResidual x = x := by
  rw [countResidual_apply, add_sub_cancel]

/-- The limiting count input splits without deleting or replacing its residual. -/
theorem countInput_decomposition (a b : ℝ) (h : E m)
    (g : CountChannelCentered (StratifiedBinaryRecord m)) :
    a • D.countSlice h + b • g =
      D.countSlice (a • h + b • D.countReadout g) + b • D.countResidual g := by
  rw [map_add, map_smul, map_smul, countResidual_apply, smul_sub]
  module

theorem countResidual_coordinate
    (x : CountChannelCentered (StratifiedBinaryRecord m)) (i : Fin m) (b : Bool) :
    (D.countResidual x).val (i,b) = (x.val (i,true) + x.val (i,false)) / 2 := by
  change x.val (i,b) - (D.countSlice (D.countReadout x)).val (i,b) = _
  rw [countSlice_apply, countReadout_apply]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [(D.positive i).ne'] <;> ring

/-- Exact affine mass differences identify B with the original joint model. -/
theorem recordWeight_sub_eq_countSlice (θ η : StratifiedBinaryParameter m)
    (x : StratifiedBinaryRecord m) :
    D.recordWeight θ x - D.recordWeight η x =
      (D.countSlice (WithLp.toLp 2 (fun i => (θ i).val - (η i).val))).val x := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [recordWeight] <;> ring

/-! ## Actual Gaussian law in the original half-L¹ count space -/

/-- A linear projection into the zero-sum space. It is the identity on every
zero-sum full vector, hence almost surely on the actual count Gaussian. -/
def centerCountProjection : EuclideanSpace ℝ (StratifiedBinaryRecord m) →L[ℝ]
    CountChannelCentered (StratifiedBinaryRecord m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => ⟨fun x => g x - D.centerMass x * ∑ y, g y, by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, D.centerMass_sum]
      ring⟩
    map_add' := by
      intro g h
      apply Subtype.ext
      funext x
      change g x + h x - D.centerMass x * (∑ y, (g y + h y)) =
        (g x - D.centerMass x * ∑ y, g y) + (h x - D.centerMass x * ∑ y, h y)
      rw [Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c g
      apply Subtype.ext
      funext x
      change c * g x - D.centerMass x * (∑ y, c * g y) =
        c * (g x - D.centerMass x * ∑ y, g y)
      rw [← Finset.mul_sum]
      ring }

@[simp] theorem centerCountProjection_apply
    (g : EuclideanSpace ℝ (StratifiedBinaryRecord m)) (x : StratifiedBinaryRecord m) :
    (D.centerCountProjection g).val x = g x - D.centerMass x * ∑ y, g y := rfl

theorem centerCountProjection_ae :
    ∀ᵐ g ∂D.centerCountGaussian, (D.centerCountProjection g).val = g.ofLp := by
  filter_upwards [D.centerCountGaussian_zeroSum_ae] with g hg
  funext x
  simp [hg]

theorem centerCountProjection_massDerivative (h : E m) :
    D.centerCountProjection (gaussianMatrixMap D.massDerivativeMatrix h) = D.countSlice h := by
  apply Subtype.ext
  funext x
  change (D.massDerivativeMatrix *ᵥ h) x -
    D.centerMass x * (∑ y, (D.massDerivativeMatrix *ᵥ h) y) = (D.countSlice h).val x
  rw [← D.countSlice_matrix h, (D.countSlice h).property, mul_zero, sub_zero]

theorem countReadout_centerCountProjection
    (g : EuclideanSpace ℝ (StratifiedBinaryRecord m)) :
    D.countReadout (D.centerCountProjection g) = D.centerGaussianReadout g := by
  ext i
  rw [countReadout_apply, centerCountProjection_apply, centerCountProjection_apply,
    D.centerGaussianReadout_apply]
  simp only [centerMass]
  ring

theorem countResidual_centerCountProjection
    (g : EuclideanSpace ℝ (StratifiedBinaryRecord m)) :
    D.countResidual (D.centerCountProjection g) =
      D.centerCountProjection (D.centerGaussianResidual g) := by
  rw [D.centerGaussianResidual_apply, map_sub, D.centerCountProjection_massDerivative,
    countResidual_apply, D.countReadout_centerCountProjection]

/-- The original zero-sum half-L¹ Gaussian, with all category directions. -/
def centeredCountGaussianLaw : Measure (CountChannelCentered (StratifiedBinaryRecord m)) :=
  D.centerCountGaussian.map D.centerCountProjection

instance centeredCountGaussianLaw_probability : IsProbabilityMeasure D.centeredCountGaussianLaw :=
  (Measure.isProbabilityMeasure_map_iff D.centerCountProjection.measurable.aemeasurable).mpr inferInstance

/-- Actual residual law on the same ambient count space. -/
def centeredResidualGaussianLaw : Measure (CountChannelCentered (StratifiedBinaryRecord m)) :=
  D.centerCountGaussian.map (D.centerCountProjection.comp D.centerGaussianResidual)

instance centeredResidualGaussianLaw_probability :
    IsProbabilityMeasure D.centeredResidualGaussianLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (D.centerCountProjection.comp D.centerGaussianResidual).measurable.aemeasurable).mpr inferInstance

theorem centeredResidualGaussianLaw_readout_zero :
    ∀ᵐ r ∂D.centeredResidualGaussianLaw, D.countReadout r = 0 := by
  rw [centeredResidualGaussianLaw, ae_map_iff
    (D.centerCountProjection.comp D.centerGaussianResidual).measurable.aemeasurable
    (isClosed_eq D.countReadout.continuous continuous_const).measurableSet]
  apply Filter.Eventually.of_forall
  intro g
  change D.countReadout (D.centerCountProjection (D.centerGaussianResidual g)) = 0
  rw [← D.countResidual_centerCountProjection, D.countReadout_countResidual]

/-- The actual count law is the image of the independent efficient and full
residual laws. This equality preserves every measurable risk, including ∞. -/
theorem centeredCountGaussianLaw_product :
    centeredCountGaussianLaw D =
      (D.centerReadoutGaussianLaw.prod D.centeredResidualGaussianLaw).map
        (fun z => D.countSlice z.1 + z.2) := by
  have hj := D.centerGaussianReadout_residual_jointLaw
  have hm := congrArg
    (fun μ : Measure (E m × EuclideanSpace ℝ (StratifiedBinaryRecord m)) =>
      μ.map (fun z => D.countSlice z.1 + D.centerCountProjection z.2)) hj
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hm
  have he : (fun g => D.countSlice (D.centerGaussianReadout g) +
      D.centerCountProjection (D.centerGaussianResidual g)) = D.centerCountProjection := by
    funext g
    rw [← D.countReadout_centerCountProjection, ← D.countResidual_centerCountProjection,
      D.countSlice_add_residual]
  change (D.centerCountGaussian.map (fun g => D.countSlice (D.centerGaussianReadout g) +
      D.centerCountProjection (D.centerGaussianResidual g))) = _ at hm
  rw [he] at hm
  rw [centeredCountGaussianLaw, hm]
  rw [centeredResidualGaussianLaw]
  have hr : D.centerCountGaussian.map (D.centerCountProjection.comp D.centerGaussianResidual) =
      (D.centerCountGaussian.map D.centerGaussianResidual).map D.centerCountProjection := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hp := Measure.map_prod_map D.centerReadoutGaussianLaw
    (D.centerCountGaussian.map D.centerGaussianResidual) measurable_id
    D.centerCountProjection.measurable
  rw [Measure.map_id] at hp
  rw [hr, hp, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem centeredCountGaussianLaw_readout :
    D.centeredCountGaussianLaw.map D.countReadout = D.centerReadoutGaussianLaw := by
  rw [centeredCountGaussianLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  change D.centerCountGaussian.map (fun g => D.countReadout (D.centerCountProjection g)) = _
  simp_rw [D.countReadout_centerCountProjection]
  exact D.centerGaussianReadout_law

/-- Exact product representation of every shifted, scaled limiting input.
In particular `a = sqrt(1+λ)` and `b = sqrt(λ)` include λ = 0. -/
theorem centeredCountGaussianLaw_input_product (a b : ℝ) (h : E m) :
    D.centeredCountGaussianLaw.map (fun g => a • D.countSlice h + b • g) =
      (D.centerReadoutGaussianLaw.prod D.centeredResidualGaussianLaw).map
        (fun z => D.countSlice (a • h + b • z.1) + b • z.2) := by
  rw [D.centeredCountGaussianLaw_product, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, smul_add, map_add, map_smul]
  module

end StratifiedBinaryDesign
end FormalDP
