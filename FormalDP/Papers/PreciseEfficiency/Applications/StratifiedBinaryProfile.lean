import FormalDP.Papers.PreciseEfficiency.Applications.StratifiedBinaryCount
import FormalDP.PrivateStatistics.Risk.ProfileResidualReduction
import FormalDP.PrivateStatistics.Risk.CoordinateProfile

/-!
# Full-kernel reduction of the stratified binary Gaussian experiment

Source: the arbitrary-mechanism converse for `thm:stratified-binary-efficiency`
in Section S9 of the DP supplement. The input retains every protected category
in its original zero-sum half-L¹ space. The common residual average and the
contractive readout preserve each parameter's full extended risk.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators RealInnerProductSpace Matrix
namespace FormalDP
namespace StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

/-- The actual full-count Gaussian input with signal scale a and noise scale b. -/
def countProfileInput (a b : ℝ) (h : E m) :
    ProbabilityMeasure (CountChannelCentered (StratifiedBinaryRecord m)) :=
  ⟨D.centeredCountGaussianLaw.map (fun g => a • D.countSlice h + b • g),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

theorem countProfileInput_zero (a : ℝ) (h : E m) :
    (D.countProfileInput a 0 h : Measure _) = Measure.dirac (a • D.countSlice h) := by
  change D.centeredCountGaussianLaw.map (fun g => a • D.countSlice h + (0 : ℝ) • g) = _
  simp

/-- The centered efficient Gaussian expressed in the exact L¹ profile coordinates. -/
def readoutProfileNoise (b : ℝ) : ProbabilityMeasure (CoordinateL1 m) :=
  ⟨D.centerReadoutGaussianLaw.map
      (b • (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

instance readoutProfileNoise_isGaussian (b : ℝ) :
    IsGaussian (D.readoutProfileNoise b : Measure (CoordinateL1 m)) :=
  inferInstanceAs (IsGaussian (D.centerReadoutGaussianLaw.map
    (b • (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap)))

theorem readoutProfileNoise_mean (b : ℝ) :
    (∫ x, x ∂(D.readoutProfileNoise b : Measure (CoordinateL1 m))) = 0 := by
  change (∫ x, x ∂D.centerReadoutGaussianLaw.map
    (b • (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap)) = 0
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id,
    D.centerReadoutGaussianLaw_mean, map_zero]

theorem readoutProfileNoise_quadraticRisk (b : ℝ) (W : E m →L[ℝ] E m) :
    (∫⁻ x, quadraticLoss W 0 ((weightedL1CoordinateEquiv D.weight D.positive).symm x)
      ∂(D.readoutProfileNoise b : Measure (CoordinateL1 m))) =
      ∫⁻ x, quadraticLoss W 0 (b • x) ∂D.centerReadoutGaussianLaw := by
  change (∫⁻ x, quadraticLoss W 0 ((weightedL1CoordinateEquiv D.weight D.positive).symm x)
    ∂D.centerReadoutGaussianLaw.map
      (fun x : E m => b • weightedL1CoordinateEquiv D.weight D.positive x)) = _
  rw [lintegral_map
    (f := fun x : CoordinateL1 m => quadraticLoss W 0
      ((weightedL1CoordinateEquiv D.weight D.positive).symm x))
    (g := fun x : E m => b • weightedL1CoordinateEquiv D.weight D.positive x)
    (by exact (measurable_quadraticLoss W 0).comp (by fun_prop)) (by fun_prop)]
  congr 1
  funext x
  simp

/-- Parameter-shifted efficient input, before applying any output kernel. -/
def readoutProfileInput (a b : ℝ) (h : E m) : ProbabilityMeasure (CoordinateL1 m) :=
  ⟨(D.readoutProfileNoise b : Measure (CoordinateL1 m)).map
      (fun x => a • weightedL1CoordinateEquiv D.weight D.positive h + x),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

theorem readoutProfileInput_map (a b : ℝ) (h : E m) :
    (D.readoutProfileInput a b h : Measure (CoordinateL1 m)) =
      D.centerReadoutGaussianLaw.map
        (fun x => weightedL1CoordinateEquiv D.weight D.positive (a • h + b • x)) := by
  change ((D.centerReadoutGaussianLaw.map
    (b • (weightedL1CoordinateEquiv D.weight D.positive).toContinuousLinearMap)).map _) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

/-- Actual independent-product law, with no omitted ambient residual directions. -/
theorem countProfileInput_product (a b : ℝ) (h : E m) :
    (D.countProfileInput a b h : Measure (CountChannelCentered (StratifiedBinaryRecord m))) =
      (((D.readoutProfileInput a b h : Measure (CoordinateL1 m)).prod
        D.centeredResidualGaussianLaw).map
          (fun p => D.profileCountSlice p.1 + b • p.2)) := by
  change D.centeredCountGaussianLaw.map _ = _
  rw [D.centeredCountGaussianLaw_input_product, D.readoutProfileInput_map]
  have hp := Measure.map_prod_map D.centerReadoutGaussianLaw D.centeredResidualGaussianLaw
    (show Measurable (fun x => weightedL1CoordinateEquiv D.weight D.positive
      (a • h + b • x)) by fun_prop) measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [profileCountSlice]

theorem centeredResidualGaussianLaw_profileReadout_zero :
    ∀ᵐ r ∂D.centeredResidualGaussianLaw, D.profileCountReadout r = 0 := by
  filter_upwards [D.centeredResidualGaussianLaw_readout_zero] with r hr
  simp [profileCountReadout, hr]

theorem readoutProfileInput_risk {κ : ℝ}
    (L : ProfileKernel κ (CoordinateL1 m) (E m)) (a b : ℝ)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) (h : E m) :
    profileRisk L (D.readoutProfileInput a b h : Measure (CoordinateL1 m))
      (fun z => loss (z - h)) =
      L.coordinateScaledLocationRisk (D.readoutProfileNoise b : Measure (CoordinateL1 m))
        (weightedL1CoordinateEquiv D.weight D.positive).symm a loss h := by
  unfold profileRisk ProfileKernel.coordinateScaledLocationRisk
  change (∫⁻ x, ∫⁻ z, loss (z-h) ∂L.kernel x
    ∂(D.readoutProfileNoise b : Measure (CoordinateL1 m)).map
      (fun x => a • weightedL1CoordinateEquiv D.weight D.positive h + x)) = _
  rw [lintegral_map (Measurable.lintegral_kernel (by fun_prop)) (by fun_prop)]
  rfl

/-- Every ambient kernel has the same risk as its common-residual average. -/
theorem countProfileInput_average_risk {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m))
    (a b : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) (h : E m) :
    profileRisk K (D.countProfileInput a b h : Measure _) (fun z => loss (z - h)) =
      (K.residualAverage D.profileCountSlice
        (fun u v => (D.profileCountSlice_isometry.dist_eq u v).le)
        D.centeredResidualGaussianLaw b hκ hκ1).coordinateScaledLocationRisk
          (D.readoutProfileNoise b : Measure (CoordinateL1 m))
          (weightedL1CoordinateEquiv D.weight D.positive).symm a loss h := by
  rw [D.countProfileInput_product, ← ProfileKernel.residualAverage_risk
    K D.profileCountSlice _ D.centeredResidualGaussianLaw b hκ hκ1 _ _ (by fun_prop)]
  exact D.readoutProfileInput_risk _ a b loss hloss h

/-- Full ambient and efficient-input minimax values agree for every measurable
nonnegative displacement loss, without a finite-risk assumption. -/
theorem countProfileMinimaxRisk_eq {κ : ℝ} (a b : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
      ⨆ h : E m, profileRisk K (D.countProfileInput a b h : Measure _)
        (fun z => loss (z - h))) =
      ⨅ L : ProfileKernel κ (CoordinateL1 m) (E m), ⨆ h : E m,
        L.coordinateScaledLocationRisk (D.readoutProfileNoise b : Measure (CoordinateL1 m))
          (weightedL1CoordinateEquiv D.weight D.positive).symm a loss h := by
  simp_rw [D.countProfileInput_product]
  rw [residualProfileMinimaxRisk_eq D.profileCountSlice
    (fun u v => (D.profileCountSlice_isometry.dist_eq u v).le)
    D.profileCountReadout (fun x y => D.profileCountReadout_lipschitz.dist_le_mul x y |>.trans_eq (by simp))
    D.profileCountReadout_profileCountSlice D.centeredResidualGaussianLaw b
    D.centeredResidualGaussianLaw_profileReadout_zero hκ hκ1
    (D.readoutProfileInput a b) (fun h z => loss (z-h)) (by intro h; fun_prop)]
  simp_rw [D.readoutProfileInput_risk _ a b loss hloss]

/-- The finite Gaussian experiment has its full-kernel location value.
This includes zero sampling noise and both privacy-profile endpoints. -/
theorem countProfileMinimaxRisk_gaussian {κ : ℝ} (a b : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
      ⨆ h : E m, profileRisk K (D.countProfileInput a b h : Measure _)
        (quadraticLoss W h)) =
      (ENNReal.ofReal (a ^ 2))⁻¹ *
        ((∫⁻ x, quadraticLoss W 0 (b • x) ∂D.centerReadoutGaussianLaw) +
          centeredAdditiveProfileValue κ (fun x => quadraticLoss W 0
            ((weightedL1CoordinateEquiv D.weight D.positive).symm x))) := by
  calc
    _ = ⨅ L : ProfileKernel κ (CoordinateL1 m) (E m), ⨆ h : E m,
        L.coordinateScaledLocationRisk (D.readoutProfileNoise b : Measure (CoordinateL1 m))
          (weightedL1CoordinateEquiv D.weight D.positive).symm a (quadraticLoss W 0) h := by
      convert D.countProfileMinimaxRisk_eq a b hκ hκ1 _
        (measurable_quadraticLoss W 0) using 1
      congr 1
      funext K
      congr 1
      funext h
      congr 1
      funext z
      simp only [quadraticLoss, sub_zero]
    _ = _ := by
      rw [gaussianCoordinateScaledLocationMinimaxRisk_eq (D.readoutProfileNoise b)
      (weightedL1CoordinateEquiv D.weight D.positive).symm W hW a ha hκ hκ1
      (D.readoutProfileNoise_mean b), D.readoutProfileNoise_quadraticRisk]

theorem centerReadoutGaussianLaw_weightedRisk (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (b : ℝ) :
    (∫⁻ x, quadraticLoss (coordinateWeightOperator w) 0 (b • x)
      ∂D.centerReadoutGaussianLaw) =
        ENNReal.ofReal (b ^ 2 * ∑ i, w i / (4 * D.weight i)) := by
  have hbase : (∫⁻ x, quadraticLoss (coordinateWeightOperator w) 0 x
      ∂D.centerReadoutGaussianLaw) = ENNReal.ofReal (∑ i, w i / (4 * D.weight i)) := by
    simp_rw [quadraticLoss_coordinateWeightOperator, PiLp.zero_apply, sub_zero,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)),
      ENNReal.ofReal_mul (hw _)]
    rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
    have hi (i : Fin m) := lintegral_const_mul (ENNReal.ofReal (w i))
      (show Measurable (fun x : E m => ENNReal.ofReal ((x i)^2)) by fun_prop)
      (μ := D.centerReadoutGaussianLaw)
    simp_rw [hi, D.centerReadoutGaussianLaw_coordinate_lintegral]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i)
      (mul_pos (by norm_num) (D.positive i)).le)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ENNReal.ofReal_mul (hw i)]
    congr 1
    ring
  have hscale (x : E m) : quadraticLoss (coordinateWeightOperator w) 0 (b • x) =
      ENNReal.ofReal (b ^ 2) * quadraticLoss (coordinateWeightOperator w) 0 x := by
    simp only [quadraticLoss, sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← ENNReal.ofReal_mul (sq_nonneg b)]
    congr 1
    ring
  simp_rw [hscale]
  rw [lintegral_const_mul _ (measurable_quadraticLoss _ _), hbase,
    ← ENNReal.ofReal_mul (sq_nonneg b)]

/-- Exact value over all ambient profile kernels for the original diagonal
loss. No independence or additivity is imposed on competing kernels. -/
theorem countProfileMinimaxRisk_weighted {κ : ℝ} (a b : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
      ⨆ h : E m, profileRisk K (D.countProfileInput a b h : Measure _)
        (quadraticLoss (coordinateWeightOperator w) h)) =
      ENNReal.ofReal ((b ^ 2 * ∑ i, w i / (4 * D.weight i) +
        scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / a ^ 2) := by
  rw [D.countProfileMinimaxRisk_gaussian a b ha hκ hκ1 _
    (coordinateWeightOperator_positiveDefinite w hw),
    D.centerReadoutGaussianLaw_weightedRisk w (fun i => (hw i).le)]
  have he : (fun x => quadraticLoss (coordinateWeightOperator w) 0
      ((weightedL1CoordinateEquiv D.weight D.positive).symm x)) =
        weightedCoordinateLoss D.weight w := by
    funext x
    exact (weightedCoordinateLoss_eq_quadratic D.weight w D.positive x).symm
  rw [he, ← weightedCoordinateProfileValue,
    weightedCoordinateProfileValue_eq hκ hκ1 D.weight w D.positive (fun i => (hw i).le)]
  have hs : 0 ≤ b^2 * ∑ i, w i / (4 * D.weight i) :=
    mul_nonneg (sq_nonneg b) (Finset.sum_nonneg (fun i _ =>
      div_nonneg (hw i).le (mul_pos (by norm_num) (D.positive i)).le))
  have hn : 0 ≤ scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2 :=
    mul_nonneg (scalarProfileMoment_pos hκ hκ1).le
      (Finset.sum_nonneg (fun i _ => div_nonneg (hw i).le (sq_nonneg _)))
  rw [← ENNReal.ofReal_add hs hn, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero ha),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))]
  congr 1
  ring

/-- The original finite-λ constant, including λ = 0 and κ = 0,1. -/
theorem countProfileMinimaxRisk_finite {κ : ℝ} (lam : ℝ) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
      ⨆ h : E m, profileRisk K
        (D.countProfileInput (Real.sqrt (1+lam)) (Real.sqrt lam) h : Measure _)
        (quadraticLoss (coordinateWeightOperator w) h)) =
      ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
        scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) := by
  rw [D.countProfileMinimaxRisk_weighted _ _ (Real.sqrt_pos.mpr (by linarith)).ne'
    hκ hκ1 w hw, Real.sq_sqrt hlam, Real.sq_sqrt (by linarith : 0 ≤ 1+lam)]

/-- The privacy-dominated slice value does not depend on a balanced center:
its entire input law is the deterministic derivative slice `B h`. -/
theorem countProfileMinimaxRisk_slice {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
      ⨆ h : E m, profileRisk K (Measure.dirac (D.countSlice h))
        (quadraticLoss (coordinateWeightOperator w) h)) =
      ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) := by
  simpa only [D.countProfileInput_zero, one_smul, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, zero_add, div_one] using
      D.countProfileMinimaxRisk_weighted 1 0 one_ne_zero hκ hκ1 w hw

/-- Apply the original contractive count readout, add feasible noise, and
rescale the action. The resulting profile is valid on the entire count space. -/
def countAdditiveProfile {κ : ℝ} (N : CenteredAdditiveProfile κ (CoordinateL1 m))
    (a : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m) :=
  (N.kernel.postprocess (fun z => a⁻¹ • (weightedL1CoordinateEquiv D.weight D.positive).symm z)
    (by fun_prop)).pullback D.profileCountReadout D.profileCountReadout.measurable hκ hκ1
      (fun x y => D.profileCountReadout_lipschitz.dist_le_mul x y |>.trans_eq (by simp))

/-- The full actual output law of the ambient additive extension. -/
theorem countAdditiveProfile_apply {κ : ℝ}
    (N : CenteredAdditiveProfile κ (CoordinateL1 m)) (a : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : CountChannelCentered (StratifiedBinaryRecord m)) :
    (D.countAdditiveProfile N a hκ hκ1).kernel x =
      (((N.noise : Measure (CoordinateL1 m)).map
        (weightedL1CoordinateEquiv D.weight D.positive).symm).map
          (fun z => a⁻¹ • (D.countReadout x + z))) := by
  rw [countAdditiveProfile, ProfileKernel.pullback_kernel_apply,
    ProfileKernel.postprocess_kernel, N.additive,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [profileCountReadout]

theorem countAdditiveProfile_risk {κ : ℝ}
    (N : CenteredAdditiveProfile κ (CoordinateL1 m)) (a b : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) (h : E m) :
    profileRisk (D.countAdditiveProfile N a hκ hκ1)
      (D.countProfileInput a b h : Measure _) (quadraticLoss W h) =
      (ENNReal.ofReal (a ^ 2))⁻¹ *
        ((∫⁻ x, quadraticLoss W 0 (b • x) ∂D.centerReadoutGaussianLaw) +
          ∫⁻ x, quadraticLoss W 0 ((weightedL1CoordinateEquiv D.weight D.positive).symm x)
            ∂(N.noise : Measure (CoordinateL1 m))) := by
  have he : quadraticLoss W h = (fun z => quadraticLoss W 0 (z-h)) := by
    funext z
    simp only [quadraticLoss, sub_zero]
  rw [he, countAdditiveProfile, D.countProfileInput_product,
    ProfileKernel.pullback_residual_risk _ D.profileCountSlice D.profileCountReadout _
      D.profileCountReadout_profileCountSlice D.centeredResidualGaussianLaw b
      D.centeredResidualGaussianLaw_profileReadout_zero hκ hκ1
      (D.readoutProfileInput a b h : Measure (CoordinateL1 m))
      (fun z : E m => quadraticLoss W 0 (z-h))
      (show Measurable (fun z : E m => quadraticLoss W 0 (z-h)) from
        (measurable_quadraticLoss W 0).comp (by fun_prop)),
    D.readoutProfileInput_risk _ a b _ (measurable_quadraticLoss W 0),
    N.coordinateScaledLocationRisk_quadratic (D.readoutProfileNoise b)
      (weightedL1CoordinateEquiv D.weight D.positive).symm W hW a ha
      (gaussian_normSecondMoment_ne_top
        (μ := (D.readoutProfileNoise b : Measure (CoordinateL1 m))))
      (D.readoutProfileNoise_mean b), D.readoutProfileNoise_quadraticRisk]

/-- Independent canonical coordinate noises supply a genuine ambient
minimizer, simultaneously at every parameter of the limiting experiment. -/
theorem exists_countProfile_attaining {κ : ℝ} (a b : ℝ) (ha : a ≠ 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ N : CenteredAdditiveProfile κ (CoordinateL1 m),
      (N.noise : Measure (CoordinateL1 m)).map
        (weightedL1CoordinateEquiv D.weight D.positive).symm =
          (Measure.pi (fun i => (scalarProfileOptimalLaw κ).map
            (fun z : ℝ => z / D.weight i))).map (WithLp.toLp 2) ∧
      ∀ h : E m, profileRisk (D.countAdditiveProfile N a hκ hκ1)
        (D.countProfileInput a b h : Measure _) (quadraticLoss (coordinateWeightOperator w) h) =
          ENNReal.ofReal ((b ^ 2 * ∑ i, w i / (4 * D.weight i) +
            scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / a ^ 2) := by
  obtain ⟨N, hlaw, hrisk, _⟩ := exists_weightedCoordinateProfile_attaining hκ hκ1
    D.weight w D.positive (fun i => (hw i).le)
  refine ⟨N, hlaw, fun h => ?_⟩
  rw [← D.countProfileMinimaxRisk_weighted a b ha hκ hκ1 w hw,
    D.countAdditiveProfile_risk N a b ha hκ hκ1 _ (coordinateWeightOperator_positiveDefinite w hw),
    D.countProfileMinimaxRisk_gaussian a b ha hκ hκ1 _ (coordinateWeightOperator_positiveDefinite w hw)]
  congr 2
  have he : (fun x => quadraticLoss (coordinateWeightOperator w) 0
      ((weightedL1CoordinateEquiv D.weight D.positive).symm x)) =
        weightedCoordinateLoss D.weight w := by
    funext x
    exact (weightedCoordinateLoss_eq_quadratic D.weight w D.positive x).symm
  rw [he, hrisk, ← weightedCoordinateProfileValue,
    weightedCoordinateProfileValue_eq hκ hκ1 D.weight w D.positive (fun i => (hw i).le)]

end StratifiedBinaryDesign
end FormalDP
