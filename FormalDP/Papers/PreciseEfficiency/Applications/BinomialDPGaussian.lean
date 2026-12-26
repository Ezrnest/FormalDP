import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDPCount
import FormalDP.Probability.RealAdditiveMoments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The actual Binomial count Gaussian in efficient and ancillary coordinates

Source: `subsec:binomial-transition-proof`, reduction to conditional noise laws.
The law is derived from the original categorical covariance, with both
ancillary coordinates retained. The product representation supplies independence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

def binomialDPCountDualCoordinates (t : E 3) : E 3 :=
  WithLp.toLp 2 ![t 0/3-2*t 1+2*t 2, 2*t 0/3-2*t 1, t 0+2*t 2]

private theorem binomialDPCountCoordinates_inner (x t : E 3) :
    ⟪binomialDPCountCoordinates (countStateCenteredEmbedding x), t⟫ =
      ⟪x, binomialDPCountDualCoordinates t⟫ := by
  rw [binomialDPCountCoordinates_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    countStateCenteredEmbedding, binomialDPCountDualCoordinates]
  ring

/-- The original categorical covariance becomes diag(1/12, 3/4, 1).
This computes all cross-covariances as well as the three marginal variances. -/
theorem binomialDPCountCoordinates_covariance (t : E 3) :
    ⟪binomialDPCountDualCoordinates t,
      categoricalCountCovarianceOperator binomialThreeCategoricalCenter
        (binomialDPCountDualCoordinates t)⟫ =
      (t 0)^2/12 + 3*(t 1)^2/4 + (t 2)^2 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [← operatorMatrix_quadratic]
  simp only [categoricalCountCovarianceOperator, ContinuousLinearEquiv.apply_symm_apply]
  norm_num [categoricalCovariance, binomialThreeCategoricalCenter,
    binomialDPCountDualCoordinates, Matrix.mulVec, Matrix.diagonal, Matrix.cons_val, h02, h12, h21, dotProduct, Fin.sum_univ_succ]
  ring

/-- The actual auxiliary law with covariance λ diag(3/4,1). -/
def binomialDPAncillaryGaussianLaw (lam : ℝ≥0) : Measure (E 2) :=
  ((gaussianReal 0 (3*lam/4)).prod (gaussianReal 0 lam)).map
    (fun r : ℝ × ℝ => WithLp.toLp 2 ![r.1, r.2])

instance binomialDPAncillaryGaussianLaw_probability (lam : ℝ≥0) :
    IsProbabilityMeasure (binomialDPAncillaryGaussianLaw lam) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The product of the efficient Gaussian coordinate and both ancillary
coordinates, in the manuscript's (u,r₁,r₂) order. -/
def binomialDPCountGaussianLaw (lam : ℝ≥0) (m : ℝ) : Measure (E 3) :=
  ((gaussianReal m (lam/12)).prod (binomialDPAncillaryGaussianLaw lam)).map
    (fun z : ℝ × E 2 => WithLp.toLp 2 ![z.1, z.2 0, z.2 1])

instance binomialDPCountGaussianLaw_probability (lam : ℝ≥0) (m : ℝ) :
    IsProbabilityMeasure (binomialDPCountGaussianLaw lam m) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem binomialDPAncillaryGaussianLaw_charFun (lam : ℝ≥0) (t : E 2) :
    charFun (binomialDPAncillaryGaussianLaw lam) t =
      Complex.exp (-(lam : ℂ)*(3*(t 0 : ℂ)^2/4+(t 1 : ℂ)^2)/2) := by
  rw [binomialDPAncillaryGaussianLaw, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have hi (r : ℝ × ℝ) : ⟪WithLp.toLp 2 ![r.1,r.2], t⟫ = t 0*r.1 + t 1*r.2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp_rw [hi, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((t 0*x : ℝ) : ℂ)*Complex.I))
    (fun x : ℝ => Complex.exp (((t 1*x : ℝ) : ℂ)*Complex.I))]
  simp_rw [Complex.ofReal_mul]
  rw [← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Characteristic function of the independent coordinate representation. -/
theorem binomialDPCountGaussianLaw_charFun (lam : ℝ≥0) (m : ℝ) (t : E 3) :
    charFun (binomialDPCountGaussianLaw lam m) t =
      Complex.exp (-(lam : ℂ)*((t 0 : ℂ)^2/12+3*(t 1 : ℂ)^2/4+(t 2 : ℂ)^2)/2) *
        Complex.exp ((m : ℂ)*(t 0 : ℂ)*Complex.I) := by
  rw [binomialDPCountGaussianLaw, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have hi (z : ℝ × E 2) :
      ⟪WithLp.toLp 2 ![z.1, z.2 0, z.2 1], t⟫ =
        t 0*z.1 + ⟪z.2, WithLp.toLp 2 ![t 1, t 2]⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp_rw [hi, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((t 0*x : ℝ) : ℂ)*Complex.I))
    (fun r : E 2 => Complex.exp ((⟪r, WithLp.toLp 2 ![t 1,t 2]⟫ : ℝ)*Complex.I))]
  simp_rw [Complex.ofReal_mul]
  rw [← charFun_apply_real, ← charFun_apply, charFun_gaussianReal,
    binomialDPAncillaryGaussianLaw_charFun]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The original finite Gaussian count law has exactly the independent
coordinate representation, including the degenerate λ=0 endpoint. -/
theorem binomialDPCountCoordinates_gaussianLaw (lam : ℝ≥0) (L : ℝ) (h : E 1) :
    (countStateLimitLaw (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
      lam L (binomialThreeCountDerivative h) : Measure (E 3)).map
        (fun x => binomialDPCountCoordinates (countStateCenteredEmbedding x)) =
      binomialDPCountGaussianLaw lam (L*h 0) := by
  apply Measure.ext_of_charFun
  ext t
  have he : charFun ((countStateLimitLaw
      (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
      lam L (binomialThreeCountDerivative h) : Measure (E 3)).map
        (fun x => binomialDPCountCoordinates (countStateCenteredEmbedding x))) t =
      charFun (countStateLimitLaw
        (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
        lam L (binomialThreeCountDerivative h) : Measure (E 3))
        (binomialDPCountDualCoordinates t) := by
    rw [charFun_apply, charFun_apply]
    rw [integral_map (f := fun x : E 3 => Complex.exp ((⟪x,t⟫ : ℝ)*Complex.I))
      (φ := fun x : E 3 => binomialDPCountCoordinates (countStateCenteredEmbedding x))
      (by exact (binomialDPCountCoordinates.measurable.comp
        countStateCenteredEmbedding_measurable).aemeasurable) (by fun_prop)]
    simp_rw [binomialDPCountCoordinates_inner]
  have hm : ⟪L • binomialThreeCountDerivative h, binomialDPCountDualCoordinates t⟫ =
      L*h 0*t 0 := by
    simp [binomialDPCountDualCoordinates,
      binomialThreeCountDerivative_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]
    ring
  rw [he, charFun_countStateLimitLaw _ lam.coe_nonneg,
    categoricalCountCovarianceFactor_spec, binomialDPCountCoordinates_covariance,
    hm, binomialDPCountGaussianLaw_charFun]
  push_cast
  congr 1

/-- The ancillary Gaussian gives positive probability to every nonempty
open subset at every positive finite λ. -/
theorem binomialDPAncillaryGaussianLaw_isOpenPosMeasure
    {lam : ℝ≥0} (hlam : 0 < lam) :
    (binomialDPAncillaryGaussianLaw lam).IsOpenPosMeasure := by
  letI : (gaussianReal 0 (3*lam/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (ne_of_gt (by positivity))).isOpenPosMeasure
  letI : (gaussianReal 0 lam).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hlam.ne').isOpenPosMeasure
  apply Continuous.isOpenPosMeasure_map (by fun_prop)
  intro r
  refine ⟨(r 0,r 1), ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Reading the efficient and ancillary blocks recovers their actual product
law, hence the required independence, without dropping auxiliary coordinates. -/
theorem binomialDPCountGaussianLaw_map_blocks (lam : ℝ≥0) (m : ℝ) :
    (binomialDPCountGaussianLaw lam m).map
      (fun z : E 3 => (z 0, WithLp.toLp 2 ![z 1,z 2])) =
      (gaussianReal m (lam/12)).prod (binomialDPAncillaryGaussianLaw lam) := by
  rw [binomialDPCountGaussianLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id using 1
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    fin_cases i <;> rfl

/-- Restoring all four counts from the independent coordinate law recovers
the original input measure with its half-L¹ privacy geometry. -/
theorem binomialDPCount_gaussianLaw (lam : ℝ≥0) (L : ℝ) (h : E 1) :
    (countStateLimitLaw (categoricalCountCovarianceFactor binomialThreeCategoricalCenter)
      lam L (binomialThreeCountDerivative h) : Measure (E 3)).map
        countStateCenteredEmbedding =
      (binomialDPCountGaussianLaw lam (L*h 0)).map binomialDPCountCoordinateEquiv.symm := by
  erw [← binomialDPCountCoordinates_gaussianLaw, Measure.map_map
    binomialDPCountCoordinateEquiv.symm.continuous.measurable
    (binomialDPCountCoordinates.measurable.comp countStateCenteredEmbedding_measurable)]
  congr 1
  funext x
  exact (binomialDPCountCoordinateEquiv.symm_apply_apply (countStateCenteredEmbedding x)).symm

private theorem binomialDPGaussian_noiseRisk (v : ℝ≥0) (m : ℝ)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (∫⁻ u : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((u+z-m)^2) ∂Q ∂gaussianReal m v) =
      (v : ℝ≥0∞) + ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂Q := by
  let P : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  let Qp : ProbabilityMeasure ℝ := ⟨Q, inferInstance⟩
  have hm : Measurable (fun u : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal ((u+z-m)^2) ∂Q) :=
    (by fun_prop : Measurable (fun uz : ℝ × ℝ => ENNReal.ofReal ((uz.1+uz.2-m)^2))).lintegral_prod_right'
  have hg : gaussianReal m v = (gaussianReal 0 v).map (fun u : ℝ => m+u) := by
    simpa only [zero_add] using (gaussianReal_map_const_add (μ := 0) (v := v) m).symm
  rw [hg, lintegral_map hm (by fun_prop)]
  have hi (u z : ℝ) : ENNReal.ofReal ((m+u+z-m)^2) = ENNReal.ofReal ((u+z)^2) := by
    congr 2
    ring
  simp_rw [hi]
  have he := additiveOutputProbabilityMeasure_realSecondMoment_eq_extended P Qp
    (by change (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂gaussianReal 0 v) ≠ ∞
        rw [centeredGaussian_lintegral_sq]
        exact ENNReal.coe_ne_top)
    (by exact integral_id_gaussianReal)
  change (∫⁻ z : ℝ, ENNReal.ofReal (z^2)
    ∂((gaussianReal 0 v).prod Q).map (fun z : ℝ × ℝ => z.1+z.2)) = _ at he
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)] at he
  change (∫⁻ u : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((u+z)^2) ∂Q ∂gaussianReal 0 v) =
    (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂gaussianReal 0 v) + ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂Q at he
  rw [centeredGaussian_lintegral_sq] at he
  exact he

/-- Exact sampling-plus-residual risk under the actual Gaussian input.
The residual laws need not be centered or have finite second moment. -/
theorem binomialDPCount_equivariantGaussianRisk
    {κ : ℝ} (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) (lam : ℝ≥0) (m : ℝ) :
    (∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal ((z-m)^2) ∂K.kernel x
      ∂(binomialDPCountGaussianLaw lam m).map binomialDPCountCoordinateEquiv.symm) =
      ((lam/12 : ℝ≥0) : ℝ≥0∞) +
        ∫⁻ r : E 2, ∫⁻ z : ℝ, ENNReal.ofReal (z^2)
          ∂binomialDPCountResidualLaw K r ∂binomialDPAncillaryGaussianLaw lam := by
  have hf : Measurable (fun x => ∫⁻ z : ℝ, ENNReal.ofReal ((z-m)^2) ∂K.kernel x) :=
    Measurable.lintegral_kernel (κ := K.kernel) (by fun_prop)
  erw [lintegral_map hf binomialDPCountCoordinateEquiv.symm.continuous.measurable,
    binomialDPCountGaussianLaw, lintegral_map (hf.comp binomialDPCountCoordinateEquiv.symm.continuous.measurable)
      (by fun_prop)]
  erw [lintegral_prod_symm' _ (by exact (hf.comp binomialDPCountCoordinateEquiv.symm.continuous.measurable).comp (by fun_prop))]
  change (∫⁻ r : E 2, ∫⁻ u : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((z-m)^2)
    ∂K.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u,r 0,r 1]))
    ∂gaussianReal m (lam/12) ∂binomialDPAncillaryGaussianLaw lam) = _
  calc
    _ = ∫⁻ r : E 2, ((lam/12 : ℝ≥0) : ℝ≥0∞) +
        ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂binomialDPCountResidualLaw K r
        ∂binomialDPAncillaryGaussianLaw lam := by
      apply lintegral_congr
      intro r
      calc
        _ = ∫⁻ u : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((u+z-m)^2)
            ∂binomialDPCountResidualLaw K r ∂gaussianReal m (lam/12) := by
          apply lintegral_congr
          intro u
          rw [hK r u, lintegral_map (by fun_prop) (by fun_prop)]
        _ = _ := binomialDPGaussian_noiseRisk (lam/12) m (binomialDPCountResidualLaw K r)
    _ = _ := by
      rw [lintegral_add_left measurable_const]
      simp


/-- Positive finite λ gives full support in all three Gaussian coordinates. -/
theorem binomialDPCountGaussianLaw_isOpenPosMeasure
    {lam : ℝ≥0} (hlam : 0 < lam) (m : ℝ) :
    (binomialDPCountGaussianLaw lam m).IsOpenPosMeasure := by
  letI := binomialDPAncillaryGaussianLaw_isOpenPosMeasure hlam
  letI : (gaussianReal m (lam/12)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' m (ne_of_gt (by positivity))).isOpenPosMeasure
  apply Continuous.isOpenPosMeasure_map (by fun_prop)
  intro z
  refine ⟨(z 0, WithLp.toLp 2 ![z 1,z 2]), ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Every equivariant kernel has strictly larger actual Gaussian risk than
the sum of separately optimal endpoint risks. This is still a per-kernel
statement; minimax strictness additionally requires an equivariant minimizer. -/
theorem binomialDPCount_equivariantGaussianRisk_strict
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) {lam : ℝ≥0} (hlam : 0 < lam) (m : ℝ) :
    ENNReal.ofReal ((lam : ℝ)/12+4*scalarProfileMoment κ/9) <
      ∫⁻ x, ∫⁻ z : ℝ, ENNReal.ofReal ((z-m)^2) ∂K.kernel x
        ∂(binomialDPCountGaussianLaw lam m).map binomialDPCountCoordinateEquiv.symm := by
  letI := binomialDPAncillaryGaussianLaw_isOpenPosMeasure hlam
  rw [binomialDPCount_equivariantGaussianRisk K hK,
    ENNReal.ofReal_add (by positivity) (by positivity [scalarProfileMoment_pos hκ hκ1])]
  have hv : ENNReal.ofReal ((lam : ℝ)/12) = ((lam/12 : ℝ≥0) : ℝ≥0∞) := by
    norm_cast
    exact ENNReal.ofReal_coe_nnreal
  rw [hv]
  exact ENNReal.add_lt_add_left ENNReal.coe_ne_top
    (binomialDPCount_equivariantResidualRisk_strict hκ hκ1 K hK (binomialDPAncillaryGaussianLaw lam))

end FormalDP
