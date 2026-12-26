import FormalDP.Statistics.Models.StratifiedBinary
import FormalDP.Probability.GaussianProjections

/-!
# The balanced stratified count Gaussian and its independent residual

Source: Section S9, arbitrary-mechanism converse for stratified binary rates.
All `2m` category coordinates are retained. The covariance can be singular;
zero-sum support and independence are conclusions about the actual Gaussian law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace BigOperators
namespace FormalDP
namespace StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

/-- The full centered Gaussian with the actual balanced multinomial covariance. -/
def centerCountGaussian : Measure (EuclideanSpace ℝ (StratifiedBinaryRecord m)) :=
  multivariateGaussian 0 D.centerCountCovariance

instance centerCountGaussian_isGaussian : IsGaussian D.centerCountGaussian :=
  inferInstanceAs (IsGaussian (multivariateGaussian 0 D.centerCountCovariance))

/-- The efficient Gaussian component ξ = TG in the original parameter units. -/
def centerGaussianReadout : EuclideanSpace ℝ (StratifiedBinaryRecord m) →L[ℝ] E m :=
  gaussianMatrixMap D.signedReadoutMatrix

/-- The complete residual R = (Id - BT)G. -/
def centerGaussianResidual : EuclideanSpace ℝ (StratifiedBinaryRecord m) →L[ℝ]
    EuclideanSpace ℝ (StratifiedBinaryRecord m) :=
  gaussianMatrixMap (1 - D.massDerivativeMatrix * D.signedReadoutMatrix)

/-- N(0,Dπ), using the standard Borel structure on parameter coordinates. -/
def centerReadoutGaussianLaw : Measure (E m) :=
  (stdGaussian (E m)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.centerReadoutCovariance))

instance centerReadoutGaussianLaw_isGaussian : IsGaussian D.centerReadoutGaussianLaw :=
  inferInstanceAs (IsGaussian ((stdGaussian (E m)).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.centerReadoutCovariance))))

theorem centerGaussianReadout_apply (g : EuclideanSpace ℝ (StratifiedBinaryRecord m))
    (i : Fin m) :
    D.centerGaussianReadout g i = (g (i,true) - g (i,false)) / (2 * D.weight i) :=
  D.signedReadoutMatrix_mulVec g i

theorem centerGaussianResidual_apply (g : EuclideanSpace ℝ (StratifiedBinaryRecord m)) :
    D.centerGaussianResidual g = g - gaussianMatrixMap D.massDerivativeMatrix
      (D.centerGaussianReadout g) := by
  ext x
  simp only [centerGaussianResidual, centerGaussianReadout, gaussianMatrixMap_apply]
  change ((1 - D.massDerivativeMatrix * D.signedReadoutMatrix) *ᵥ g) x =
    g x - (D.massDerivativeMatrix *ᵥ (D.signedReadoutMatrix *ᵥ g)) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem centerGaussianReadout_law :
    D.centerCountGaussian.map D.centerGaussianReadout = D.centerReadoutGaussianLaw := by
  have h := multivariateGaussian_map_matrix 0 D.centerCountCovariance
    D.centerCountCovariance_posSemidef D.signedReadoutMatrix
  rw [map_zero, D.centerReadoutCovariance_identity] at h
  unfold multivariateGaussian at h
  simpa only [centerCountGaussian, centerGaussianReadout, centerReadoutGaussianLaw,
    multivariateGaussian, zero_add] using h

theorem centerReadoutGaussianLaw_mean : (∫ x, x ∂D.centerReadoutGaussianLaw) = 0 := by
  rw [← D.centerGaussianReadout_law, integral_map (by fun_prop) (by fun_prop),
    ContinuousLinearMap.integral_comp_comm D.centerGaussianReadout IsGaussian.integrable_fun_id]
  simp [centerCountGaussian]

theorem centerReadoutGaussianLaw_covariance (i j : Fin m) :
    cov[fun x => x i, fun x => x j; D.centerReadoutGaussianLaw] =
      D.centerReadoutCovariance i j := by
  rw [← D.centerGaussianReadout_law, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  have h := multivariateGaussian_matrix_covariance 0 D.centerCountCovariance
    D.centerCountCovariance_posSemidef D.signedReadoutMatrix D.signedReadoutMatrix
    (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j)
  simp only [EuclideanSpace.basisFun_inner, D.centerReadoutCovariance_identity] at h
  simpa [centerGaussianReadout, centerCountGaussian, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, dotProduct, Matrix.mulVec] using h

theorem centerReadoutGaussianLaw_coordinate_mean (i : Fin m) :
    (∫ x, x i ∂D.centerReadoutGaussianLaw) = 0 := by
  change (∫ x, (EuclideanSpace.proj i : E m →L[ℝ] ℝ) x ∂D.centerReadoutGaussianLaw) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id,
    D.centerReadoutGaussianLaw_mean, map_zero]

theorem centerReadoutGaussianLaw_coordinate_secondMoment (i : Fin m) :
    (∫ x, (x i)^2 ∂D.centerReadoutGaussianLaw) = 1 / (4 * D.weight i) := by
  have h2 : MemLp (fun x : E m => x i) 2 D.centerReadoutGaussianLaw :=
    (IsGaussian.memLp_two_fun_id (μ := D.centerReadoutGaussianLaw)).eval_piLp i
  have hc := D.centerReadoutGaussianLaw_covariance i i
  rw [covariance_eq_sub h2 h2, D.centerReadoutGaussianLaw_coordinate_mean] at hc
  simpa [centerReadoutCovariance, pow_two] using hc

theorem centerReadoutGaussianLaw_coordinate_lintegral (i : Fin m) :
    (∫⁻ x, ENNReal.ofReal ((x i)^2) ∂D.centerReadoutGaussianLaw) =
      ENNReal.ofReal (1 / (4 * D.weight i)) := by
  have h2 : MemLp (fun x : E m => x i) 2 D.centerReadoutGaussianLaw :=
    (IsGaussian.memLp_two_fun_id (μ := D.centerReadoutGaussianLaw)).eval_piLp i
  rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
    (Filter.Eventually.of_forall (fun x => sq_nonneg (x i))),
    D.centerReadoutGaussianLaw_coordinate_secondMoment]

/-- R and ξ are independent even though the full covariance and the residual
covariance need not be invertible. -/
theorem centerGaussianResidual_readout_independent :
    IndepFun D.centerGaussianResidual D.centerGaussianReadout D.centerCountGaussian := by
  have h := multivariateGaussian_matrix_independent 0 D.centerCountCovariance
    D.centerCountCovariance_posSemidef _ _ D.centerResidual_readout_covariance_zero
  exact h

/-- The full joint law, not just its coordinate marginals, factors as a product. -/
theorem centerGaussianReadout_residual_jointLaw :
    D.centerCountGaussian.map (fun g => (D.centerGaussianReadout g, D.centerGaussianResidual g)) =
      D.centerReadoutGaussianLaw.prod
        (D.centerCountGaussian.map D.centerGaussianResidual) := by
  rw [D.centerGaussianResidual_readout_independent.symm.map_prod_eq_prod_map_map
    D.centerGaussianReadout.measurable.aemeasurable
    D.centerGaussianResidual.measurable.aemeasurable, D.centerGaussianReadout_law]

/-- The actual full Gaussian is concentrated on the original zero-sum count space. -/
theorem centerCountGaussian_zeroSum_ae :
    ∀ᵐ g ∂D.centerCountGaussian, ∑ x, g x = 0 := by
  let e : EuclideanSpace ℝ (StratifiedBinaryRecord m) := WithLp.toLp 2 (fun _ => 1)
  let L : EuclideanSpace ℝ (StratifiedBinaryRecord m) →L[ℝ] ℝ := innerSL ℝ e
  have hG : HasGaussianLaw L D.centerCountGaussian := IsGaussian.hasGaussianLaw_id.map L
  have hv : variance L D.centerCountGaussian = 0 := by
    change variance (fun g => ⟪e,g⟫) (multivariateGaussian 0 D.centerCountCovariance) = 0
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian D.centerCountCovariance_posSemidef]
    change (fun _ => (1 : ℝ)) ⬝ᵥ (D.centerCountCovariance *ᵥ (fun _ => 1)) = 0
    rw [D.centerCountCovariance_one, dotProduct_zero]
  have hm : (∫ g, L g ∂D.centerCountGaussian) = 0 := by
    rw [ContinuousLinearMap.integral_comp_comm L IsGaussian.integrable_fun_id]
    simp [centerCountGaussian]
  have h := ae_eq_integral_of_variance_eq_zero hG.memLp_two hv
  rw [hm] at h
  simpa [L, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h

end StratifiedBinaryDesign
end FormalDP
