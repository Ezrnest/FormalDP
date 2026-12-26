import FormalDP.Statistics.Models.FeatureRegression
import FormalDP.Statistics.DensityModels.LikelihoodEnvelope

/-!
# Likelihood envelopes for Gaussian means and regression

For a design vector x, widen the dominating Gaussian by a factor
2 (1 + ‖x‖). The resulting bound on the joint density and derivative
integrates in the response to a constant times (1 + ‖x‖)². Hence the
regression experiment needs only the given second design moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p d : ℕ} {σ : ℝ} (hσ : 0 < σ)
namespace GaussianEnvelope

private def factor (σ R : ℝ) (d : ℕ) :=
  (1 + σ⁻¹^2) * Real.exp (R^2 / (4*σ^2)) * 2^d

private def majorant (σ R L : ℝ) (y : E d) :=
  factor σ R d * (1+L)^(d+1) * gaussianLocationPDF 0 (2*σ*(1+L)) y

include hσ

private theorem score_bound {r L : ℝ} (hL : 0 ≤ L) :
    1 + σ⁻¹^2*r*L ≤ (1+L) * (1+σ⁻¹^2) * Real.exp (r^2/(4*σ^2)) := by
  let z := r^2/(4*σ^2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ha : σ⁻¹^2*r ≤ σ⁻¹^2 + z := by
    dsimp [z]
    field_simp
    nlinarith [sq_nonneg (r-2)]
  calc
    _ ≤ 1 + (σ⁻¹^2 + z)*L := by gcongr
    _ ≤ (1+L) * (1+σ⁻¹^2) * (z+1) := by
      nlinarith [mul_nonneg hL hz, mul_nonneg (sq_nonneg σ⁻¹) hz,
        mul_nonneg (mul_nonneg hL (sq_nonneg σ⁻¹)) hz]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by positivity)

private theorem exp_bound (u y : E d) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ L*R) :
    Real.exp (-‖y-u‖^2/(4*σ^2)) ≤ Real.exp (R^2/(4*σ^2)) *
      Real.exp (-‖y‖^2/(2*(2*σ*(1+L))^2)) := by
  have ha : ‖y‖ ≤ (1+L)*(‖y-u‖ + R) := by
    have hy := norm_le_norm_sub_add y u
    nlinarith [mul_nonneg hL (norm_nonneg (y-u))]
  have hh : ‖y‖^2 ≤ (1+L)^2 * (2*‖y-u‖^2 + 2*R^2) := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ha 2) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖y-u‖-R)]) (sq_nonneg _)
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith

private theorem scaling {L : ℝ} (hL : 0 ≤ L) :
    (1+L) * (Real.sqrt (2*Real.pi*σ^2))⁻¹^d =
      2^d * (1+L)^(d+1) * (Real.sqrt (2*Real.pi*(2*σ*(1+L))^2))⁻¹^d := by
  rw [show 2*Real.pi*(2*σ*(1+L))^2 = (2*Real.pi*σ^2)*(2*(1+L))^2 by ring,
    Real.sqrt_mul (show 0 ≤ 2*Real.pi*σ^2 by positivity), Real.sqrt_sq (by positivity),
    mul_inv, mul_pow, mul_inv, mul_pow, pow_succ]
  field_simp
  simp only [one_div, inv_pow, pow_succ]
  field_simp

private theorem bound (A : E p →L[ℝ] E d) (t : E p) (y : E d) {R L : ℝ}
    (ht : ‖t‖ ≤ R) (hA : ‖A‖ ≤ L) :
    ‖gaussianLocationPDF (A t) σ y‖ +
      ‖fderiv ℝ (fun w => gaussianLocationPDF (A w) σ y) t‖ ≤ majorant σ R L y := by
  have hL := (norm_nonneg A).trans hA
  have hR := (norm_nonneg t).trans ht
  have hu : ‖A t‖ ≤ L*R := (A.le_opNorm t).trans (mul_le_mul hA ht (norm_nonneg _) hL)
  have hd := ((gaussianLocationPDF_hasFDerivAt (A t) hσ y).comp t A.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  have hn := gaussianLocationPDF_nonneg (A t) σ y
  refine (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
  rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg hn]
  simp only [gaussianLocationScore, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hσ.le)]
  calc
    _ ≤ gaussianLocationPDF (A t) σ y * (1 + σ⁻¹^2 * ‖y-A t‖ * L) := by
      rw [mul_add,mul_one]
      ring_nf
      gcongr
    _ ≤ gaussianLocationPDF (A t) σ y *
        ((1+L) * (1+σ⁻¹^2) * Real.exp (‖y-A t‖^2/(4*σ^2))) :=
      mul_le_mul_of_nonneg_left (score_bound hσ hL) hn
    _ = (1+σ⁻¹^2)*((1+L)*(Real.sqrt (2*Real.pi*σ^2))⁻¹^d)*
        Real.exp (-‖y-A t‖^2/(4*σ^2)) := by
      rw [gaussianLocationPDF_eq_radial, ← mul_assoc, ← mul_assoc,
        show -‖y-A t‖^2/(4*σ^2) = -‖y-A t‖^2/(2*σ^2) + ‖y-A t‖^2/(4*σ^2) by ring, Real.exp_add]
      ring
    _ ≤ (1+σ⁻¹^2)*((1+L)*(Real.sqrt (2*Real.pi*σ^2))⁻¹^d)*
        (Real.exp (R^2/(4*σ^2))*Real.exp (-‖y‖^2/(2*(2*σ*(1+L))^2))) :=
      mul_le_mul_of_nonneg_left (exp_bound hσ (A t) y hL hR hu) (by positivity)
    _ = _ := by
      rw [scaling hσ hL, majorant, factor, gaussianLocationPDF_eq_radial, sub_zero]
      ring


private theorem majorant_integrable (R : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (majorant σ R L) (gaussianLocationReference d) := by
  have hi : Integrable (gaussianLocationPDF (0 : E d) (2*σ*(1+L)))
      (gaussianLocationReference d) := by
    by_contra hn
    have hh := gaussianLocationPDF_integral (0 : E d)
      (by positivity : 0 < 2*σ*(1+L))
    rw [integral_undef hn] at hh
    exact zero_ne_one hh
  exact hi.const_mul _

private theorem majorant_norm_integral (R : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ y, ‖majorant σ R L y‖ ∂gaussianLocationReference d) =
      factor σ R d * (1+L)^(d+1) := by
  have hp (y : E d) : 0 ≤ majorant σ R L y := by
    exact mul_nonneg (by unfold factor; positivity) (gaussianLocationPDF_nonneg ..)
  simp_rw [Real.norm_of_nonneg (hp _), majorant]
  rw [integral_const_mul, gaussianLocationPDF_integral _ (by positivity), mul_one]

private theorem regression_integrable (P : Measure (E p)) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (R : ℝ) :
    Integrable (fun z : E p × E 1 => majorant σ R ‖z.1‖ z.2)
      (gaussianRegressionReference P) := by
  have hm : Measurable (fun z : E p × E 1 => majorant σ R ‖z.1‖ z.2) := by
    simp only [majorant,gaussianLocationPDF_eq_radial]
    fun_prop
  refine (integrable_prod_iff (μ := P) (ν := gaussianLocationReference 1) hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [] with x
    exact majorant_integrable (d := 1) hσ R (norm_nonneg x)
  simp only [majorant_norm_integral hσ R (norm_nonneg _)]
  exact ((memLp_const (1:ℝ)).add hP.norm).integrable_sq.const_mul _

end GaussianEnvelope

namespace RegularExperiment
open GaussianEnvelope

theorem gaussianLocation_enveloped (U : Set (E p)) :
    (gaussianLocation hσ U).Enveloped := by
  refine ⟨(gaussianLocationDensity_joint p σ).coe_nnreal_real,fun y =>
    gaussianLocationPDF_contDiff σ y 1,fun n => ?_⟩
  refine ⟨_,majorant_integrable hσ n (L := 1) zero_le_one,fun y t ht => ?_⟩
  exact bound hσ (ContinuousLinearMap.id ℝ (E p)) t y ht ContinuousLinearMap.norm_id_le

theorem gaussianRegression_enveloped (P : Measure (E p)) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (U : Set (E p)) : (gaussianRegression hσ P hP U).Enveloped := by
  refine ⟨(gaussianRegressionDensity_joint p σ).coe_nnreal_real,fun z =>
    (gaussianLocationPDF_contDiff σ z.2 1).comp (linearRegressionPredictor z.1).contDiff,
    fun n => ⟨_, regression_integrable hσ P hP n, fun z t ht => ?_⟩⟩
  apply bound hσ (linearRegressionPredictor z.1) t z.2 ht
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [linearRegressionPredictor_norm]
  exact abs_real_inner_le_norm _ _

end RegularExperiment
namespace FeatureRegression
open GaussianEnvelope

/-- Keeping the original design coordinate is compatible with the
same envelope even when the feature map is many-to-one. -/
theorem experiment_enveloped {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (v : X → E p) (hv : Measurable v) (hm : MemLp v 2 P)
    (U : Set (E p)) : (experiment hσ P v hv hm U).Enveloped := by
  letI : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving (design v) (P.prod (gaussianLocationReference 1))
      (gaussianRegressionReference (P.map v)) := by
    refine ⟨design_measurable v hv,?_⟩
    have he := Measure.map_prod_map P (gaussianLocationReference 1) hv measurable_id
    rw [Measure.map_id] at he
    exact he.symm
  have he := RegularExperiment.gaussianRegression_enveloped hσ (P.map v)
    (design_memLp P v hv hm) U
  refine ⟨(density_joint v hv σ).coe_nnreal_real,fun z =>
    HasC1Envelope.smooth he (design v z),fun n => ?_⟩
  obtain ⟨g,hi,hb⟩ := HasC1Envelope.bounded he n
  exact ⟨g ∘ design v, hp.integrable_comp_of_integrable hi, fun z => hb (design v z)⟩

end FeatureRegression

end FormalDP
end
