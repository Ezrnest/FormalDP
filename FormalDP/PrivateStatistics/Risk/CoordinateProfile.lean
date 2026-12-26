import FormalDP.Probability.IndependentCoordinates
import FormalDP.PrivateStatistics.Risk.ProfileLocationMinimax
import FormalDP.PrivateStatistics.Risk.ScalarProfileEquality
import FormalDP.Privacy.ProfileProduct

/-!
# Exact profile noise for positive weighted coordinates

Source: `lem:weighted-coordinate-profile`. The coordinate map πᵢxᵢ
identifies the original weighted L¹ norm exactly; the loss reads coordinates
back as zᵢ/πᵢ. The competition class is every centered finite-second-moment
additive profile. Symmetry and independence are used only for an attainer.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

/-- Diagonal loss weights in the original Euclidean output coordinates. -/
def coordinateWeightOperator {m : ℕ} (w : Fin m → ℝ) : E m →L[ℝ] E m :=
  (operatorMatrix m).symm (Matrix.diagonal w)

theorem coordinateWeightOperator_positiveDefinite {m : ℕ}
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) : PositiveDefinite (coordinateWeightOperator w) := by
  apply (operatorMatrix_posDef_iff _).mp
  simpa only [coordinateWeightOperator, ContinuousLinearEquiv.apply_symm_apply] using
    Matrix.PosDef.diagonal hw

theorem quadraticLoss_coordinateWeightOperator {m : ℕ}
    (w : Fin m → ℝ) (θ z : E m) :
    quadraticLoss (coordinateWeightOperator w) θ z =
      ENNReal.ofReal (∑ i, w i * (z i - θ i)^2) := by
  unfold quadraticLoss
  rw [← operatorMatrix_quadratic]
  simp only [coordinateWeightOperator, ContinuousLinearEquiv.apply_symm_apply,
    dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (z i - θ i) * (w i * (z i - θ i)) = w i * (z i - θ i)^2
  ring

/-- A positive weighted-coordinate loss in exact L¹ input coordinates. -/
def weightedCoordinateLoss {m : ℕ} (π w : Fin m → ℝ) (z : CoordinateL1 m) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i, w i * (z i / π i)^2)

theorem weightedCoordinateLoss_eq_quadratic {m : ℕ}
    (π w : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (z : CoordinateL1 m) :
    weightedCoordinateLoss π w z = quadraticLoss (coordinateWeightOperator w) 0
      ((weightedL1CoordinateEquiv π hπ).symm z) := by
  simp only [quadraticLoss_coordinateWeightOperator, weightedL1CoordinateEquiv_symm_apply,
    PiLp.zero_apply, sub_zero, weightedCoordinateLoss]

theorem weightedCoordinateLoss_original_coordinates {m : ℕ}
    (π w : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (x : E m) :
    weightedCoordinateLoss π w (weightedL1CoordinateEquiv π hπ x) =
      ENNReal.ofReal (∑ i, w i * (x i)^2) := by
  unfold weightedCoordinateLoss
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [(hπ i).ne']

theorem weightedCoordinateLoss_eq_sum {m : ℕ}
    (π w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (z : CoordinateL1 m) :
    weightedCoordinateLoss π w z =
      ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal ((z i / π i)^2) := by
  unfold weightedCoordinateLoss
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
  exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_mul (hw i))

theorem weightedCoordinateLoss_lintegral {m : ℕ}
    (π w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (μ : Measure (CoordinateL1 m)) :
    (∫⁻ z, weightedCoordinateLoss π w z ∂μ) =
      ∑ i, ENNReal.ofReal (w i) * ∫⁻ z, ENNReal.ofReal ((z i / π i)^2) ∂μ := by
  simp_rw [weightedCoordinateLoss_eq_sum π w hw]
  rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (by fun_prop))

/-- The independent product of a feasible symmetric scalar law is an actual
centered additive profile for the L¹ norm, with finite second moment. -/
def scalarCoordinateProductProfile {κ : ℝ}
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (hfinite : A.noiseSecondMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (m : ℕ) : CenteredAdditiveProfile κ (CoordinateL1 m) where
  noise := coordinateL1ProductLaw (fun _ : Fin m => ⟨A.noise, A.probability⟩)
  kernel := (ProfileKernel.finiteProductPullback m (fun _ => A.kernel)
    (fun i (x : CoordinateL1 m) => x i) (fun _ => by fun_prop) hκ hκ1
    (by intro x y; simp [dist_eq_norm, PiLp.norm_eq_of_L1])).postprocess
      (WithLp.toLp 1) (by fun_prop)
  additive := by
    intro x
    rw [ProfileKernel.postprocess_kernel, ProfileKernel.finiteProductPullback_apply]
    change _ = ((Measure.pi (fun _ : Fin m => A.noise)).map (WithLp.toLp 1)).map (fun z => x + z)
    simp_rw [A.additive]
    rw [← Measure.pi_map_pi (fun i => by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  centered := coordinateL1ProductLaw_centered _
    (fun _ => A.noise_memLp_two hfinite) (fun _ => A.noise_centered)
  finiteMoment := coordinateL1ProductLaw_finiteMoment _ (fun _ => A.noise_memLp_two hfinite)

@[simp] theorem scalarCoordinateProductProfile_noise {κ : ℝ}
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (hfinite : A.noiseSecondMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (m : ℕ) :
    ((scalarCoordinateProductProfile A hfinite hκ hκ1 m).noise : Measure (CoordinateL1 m)) =
      (Measure.pi (fun _ : Fin m => A.noise)).map (WithLp.toLp 1) := rfl

/-- Reading the product law in original coordinates gives exactly independent
scaled scalar noises, rather than only the same marginal moments. -/
theorem scalarCoordinateProductProfile_originalLaw {κ : ℝ}
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (hfinite : A.noiseSecondMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {m : ℕ} (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) :
    (((scalarCoordinateProductProfile A hfinite hκ hκ1 m).noise : Measure (CoordinateL1 m)).map
      (weightedL1CoordinateEquiv π hπ).symm) =
      (Measure.pi (fun i => A.noise.map (fun z : ℝ => z / π i))).map (WithLp.toLp 2) := by
  rw [scalarCoordinateProductProfile_noise, Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.pi_map_pi (fun i => by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Every coordinate of one arbitrary additive law obeys its sharp scalar
bound. No symmetry or independence is assumed for this competitor. -/
theorem CenteredAdditiveProfile.weightedCoordinate_secondMoment_lower {κ : ℝ} {m : ℕ}
    (A : CenteredAdditiveProfile κ (CoordinateL1 m))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (i : Fin m) :
    ENNReal.ofReal (scalarProfileMoment κ / (π i)^2) ≤
      ∫⁻ z : CoordinateL1 m, ENNReal.ofReal ((z i / π i)^2) ∂(A.noise : Measure (CoordinateL1 m)) := by
  let μ := (A.noise : Measure (CoordinateL1 m)).map (fun z => z i / π i)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hline : Isometry (fun t : ℝ => (WithLp.toLp 1 (Pi.single i t) : CoordinateL1 m)) :=
    Isometry.of_dist_eq (coordinateL1_single_dist i)
  let K : ProfileKernel κ ℝ ℝ :=
    (A.kernel.pullback (fun t : ℝ => WithLp.toLp 1 (Pi.single i t))
      hline.continuous.measurable hκ hκ1 (fun s t => (coordinateL1_single_dist i s t).le)).postprocess
        (fun z => z i / π i) (by fun_prop)
  have hK (t : ℝ) : K.kernel t = μ.map (fun z => (π i)⁻¹*t+z) := by
    rw [ProfileKernel.postprocess_kernel, ProfileKernel.pullback_kernel_apply, A.additive]
    dsimp [μ]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.single_eq_same]
    ring
  have hl := scaledAdditiveProfile_secondMoment_lower_bound μ K hK hκ hκ1
    (inv_ne_zero (hπ i).ne')
  change ENNReal.ofReal ((π i)⁻¹^2 * scalarProfileMoment κ) ≤
    ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂((A.noise : Measure (CoordinateL1 m)).map
      (fun z => z i / π i)) at hl
  rw [lintegral_map (by fun_prop) (by fun_prop)] at hl
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hl

private theorem weightedCoordinate_constant_sum {κ : ℝ} {m : ℕ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (π w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) =
      ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (scalarProfileMoment κ / (π i)^2) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (scalarProfileMoment_nonneg hκ hκ1)
      (div_nonneg (hw i) (sq_nonneg _)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ENNReal.ofReal_mul (hw i)]
  congr 1
  ring

theorem CenteredAdditiveProfile.weightedCoordinate_risk_lower {κ : ℝ} {m : ℕ}
    (A : CenteredAdditiveProfile κ (CoordinateL1 m))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (π w : Fin m → ℝ)
    (hπ : ∀ i, 0 < π i) (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) ≤
      ∫⁻ z, weightedCoordinateLoss π w z ∂(A.noise : Measure (CoordinateL1 m)) := by
  rw [weightedCoordinateLoss_lintegral π w hw, weightedCoordinate_constant_sum hκ hκ1 π w hw]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul' le_rfl (A.weightedCoordinate_secondMoment_lower hκ hκ1 π hπ i)

/-- Exact coordinate energy of the independent product in original units. -/
theorem scalarCoordinateProductProfile_coordinate_secondMoment {κ : ℝ}
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (hfinite : A.noiseSecondMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {m : ℕ} (π : Fin m → ℝ) (i : Fin m)
    (v : ℝ) (hmoment : A.noiseSecondMoment = ENNReal.ofReal v) :
    (∫⁻ z : CoordinateL1 m, ENNReal.ofReal ((z i / π i)^2)
      ∂((scalarCoordinateProductProfile A hfinite hκ hκ1 m).noise : Measure (CoordinateL1 m))) =
        ENNReal.ofReal (v / (π i)^2) := by
  let P : Fin m → ProbabilityMeasure ℝ := fun _ => ⟨A.noise, A.probability⟩
  change (∫⁻ z : CoordinateL1 m, ENNReal.ofReal ((z i / π i)^2)
    ∂(coordinateL1ProductLaw P : Measure (CoordinateL1 m))) = _
  have he := lintegral_map (μ := (coordinateL1ProductLaw P : Measure (CoordinateL1 m)))
    (f := fun x : ℝ => ENNReal.ofReal ((x / π i)^2)) (g := fun z : CoordinateL1 m => z i)
    (by fun_prop) (by fun_prop)
  rw [coordinateL1ProductLaw_map_eval] at he
  rw [← he]
  have hpow (x : ℝ) : ENNReal.ofReal ((x / π i)^2) =
      ENNReal.ofReal ((π i)⁻¹^2) * ENNReal.ofReal (x^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  simp_rw [hpow]
  rw [lintegral_const_mul _ (by fun_prop)]
  change ENNReal.ofReal ((π i)⁻¹^2) * A.noiseSecondMoment = _
  rw [hmoment, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem scalarCoordinateProductProfile_weightedRisk {κ : ℝ}
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (hfinite : A.noiseSecondMoment ≠ ∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {m : ℕ} (π w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmoment : A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ)) :
    (∫⁻ z, weightedCoordinateLoss π w z
      ∂((scalarCoordinateProductProfile A hfinite hκ hκ1 m).noise : Measure (CoordinateL1 m))) =
        ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) := by
  rw [weightedCoordinateLoss_lintegral π w hw, weightedCoordinate_constant_sum hκ hκ1 π w hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalarCoordinateProductProfile_coordinate_secondMoment A hfinite hκ hκ1 π i _ hmoment]

/-- The original weighted-coordinate value, using the exact linear
identification of the input norm and the inverse-coordinate diagonal loss. -/
def weightedCoordinateProfileValue {m : ℕ} (κ : ℝ) (π w : Fin m → ℝ) : ℝ≥0∞ :=
  centeredAdditiveProfileValue κ (weightedCoordinateLoss π w)

/-- `lem:weighted-coordinate-profile`: independent canonical scalar noises
divided by their respective πᵢ attain the lower bound over the entire
centered finite-moment additive class, including both privacy endpoints. -/
theorem exists_weightedCoordinateProfile_attaining {κ : ℝ} {m : ℕ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (π w : Fin m → ℝ)
    (hπ : ∀ i, 0 < π i) (hw : ∀ i, 0 ≤ w i) :
    ∃ N : CenteredAdditiveProfile κ (CoordinateL1 m),
      (N.noise : Measure (CoordinateL1 m)).map (weightedL1CoordinateEquiv π hπ).symm =
        (Measure.pi (fun i => (scalarProfileOptimalLaw κ).map
          (fun z : ℝ => z / π i))).map (WithLp.toLp 2) ∧
      (∫⁻ z, weightedCoordinateLoss π w z ∂(N.noise : Measure (CoordinateL1 m))) =
        ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) ∧
      ∀ M : CenteredAdditiveProfile κ (CoordinateL1 m),
        (∫⁻ z, weightedCoordinateLoss π w z ∂(N.noise : Measure (CoordinateL1 m))) ≤
          ∫⁻ z, weightedCoordinateLoss π w z ∂(M.noise : Measure (CoordinateL1 m)) := by
  obtain ⟨A, hlaw, hmoment⟩ := exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1
  have hfinite : A.noiseSecondMoment ≠ ∞ := by rw [hmoment]; exact ENNReal.ofReal_ne_top
  let N := scalarCoordinateProductProfile A hfinite hκ hκ1 m
  have hr : (∫⁻ z, weightedCoordinateLoss π w z ∂(N.noise : Measure (CoordinateL1 m))) =
      ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) :=
    scalarCoordinateProductProfile_weightedRisk A hfinite hκ hκ1 π w hw hmoment
  refine ⟨N, ?_, hr, ?_⟩
  · simpa only [hlaw] using scalarCoordinateProductProfile_originalLaw A hfinite hκ hκ1 π hπ
  · intro M
    rw [hr]
    exact M.weightedCoordinate_risk_lower hκ hκ1 π w hπ hw

/-- Exact weighted L¹ additive-profile value; the infimum is a minimum by
`exists_weightedCoordinateProfile_attaining`. -/
theorem weightedCoordinateProfileValue_eq {κ : ℝ} {m : ℕ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (π w : Fin m → ℝ)
    (hπ : ∀ i, 0 < π i) (hw : ∀ i, 0 ≤ w i) :
    weightedCoordinateProfileValue κ π w =
      ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (π i)^2) := by
  obtain ⟨N, _, hr, _⟩ := exists_weightedCoordinateProfile_attaining hκ hκ1 π w hπ hw
  apply le_antisymm
  · exact (iInf_le _ N).trans hr.le
  · exact le_iInf (fun A => A.weightedCoordinate_risk_lower hκ hκ1 π w hπ hw)

end FormalDP
