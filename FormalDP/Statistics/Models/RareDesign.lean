import FormalDP.Statistics.Models.GaussianExperiment

/-!
# Rare covariates with prescribed second moments

Draw a covariate with probability 1/(m+1), rescaling by √(m+1).
Otherwise the design is zero. At each finite m all second moments
are exactly preserved. The all-zero part of the Gaussian regression
law carries no information about the parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
namespace RareDesign
variable {p : ℕ}

def active (m : ℕ) := ((m : ℝ) + 1)⁻¹
def silent (m : ℕ) := 1 - active m

theorem active_pos (m : ℕ) : 0 < active m := by unfold active; positivity

theorem silent_nonneg (m : ℕ) : 0 ≤ silent m :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem silent_le_one (m : ℕ) : silent m ≤ 1 := sub_le_self _ (active_pos m).le

theorem silent_limit : Tendsto silent atTop (𝓝 1) := by
  have hh : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold silent active
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh.inv_tendsto_atTop

def rescaled (P : Measure (E p)) (m : ℕ) :=
  P.map (fun x => √((m : ℝ) + 1) • x)

instance (P : Measure (E p)) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (rescaled P m) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

def law (P : Measure (E p)) (m : ℕ) : Measure (E p) :=
  ENNReal.ofReal (silent m) • Measure.dirac 0 +
  ENNReal.ofReal (active m) • rescaled P m

instance (P : Measure (E p)) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (law P m) := by
  constructor
  simp only [law,Measure.add_apply,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one,← ENNReal.ofReal_add (silent_nonneg m) (active_pos m).le]
  simp [silent]

theorem mass (P : Measure (E p)) (m : ℕ) :
    ENNReal.ofReal (silent m) ≤ law P m {0} := by
  rw [law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

variable {P : Measure (E p)} (hP : MemLp id 2 P)
include hP

theorem rescaled_memLp (m : ℕ) : MemLp id 2 (rescaled P m) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable (by fun_prop)).mpr
    (hP.const_smul (√((m : ℝ) + 1)))

theorem memLp (m : ℕ) : MemLp id 2 (law P m) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((rescaled_memLp hP m).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      |>.smul_measure ENNReal.ofReal_ne_top)

theorem moment (m : ℕ) : designMoment (law P m) = designMoment P := by
  ext i j
  have hm := rescaled_memLp hP m
  have hi (l : Fin p) : MemLp (fun x : E p => x l) 2 (rescaled P m) :=
    hm.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  have hij : Integrable (fun x : E p => x i * x j) (rescaled P m) :=
    (hi i).integrable_mul (hi j)
  change (∫ x, x i * x j ∂law P m) = _
  rw [law, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hij.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_dirac,
    integral_smul_measure,ENNReal.toReal_ofReal (active_pos m).le]
  simp only [PiLp.zero_apply,mul_zero,zero_add,smul_eq_mul]
  rw [rescaled,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [PiLp.smul_apply,smul_eq_mul,
    mul_mul_mul_comm (√((m : ℝ) + 1)) _ (√((m : ℝ) + 1)) _,Real.mul_self_sqrt (by positivity : 0 ≤ (m : ℝ) + 1)]
  rw [integral_const_mul, active, inv_mul_cancel_left₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
  rfl

omit hP
variable {σ : ℝ}

def zeroEvent (p : ℕ) : Set (E p × E 1) := {z | z.1 = 0}

theorem measurable_zeroEvent (p : ℕ) : MeasurableSet (zeroEvent p) :=
  measurable_fst (measurableSet_singleton _)

theorem restrict_zero (hσ : 0 < σ) (θ : E p) :
    (gaussianRegressionLaw P σ θ).restrict (zeroEvent p) =
      (gaussianRegressionLaw P σ 0).restrict (zeroEvent p) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    gaussianRegressionLaw_apply hσ P θ (hs.inter (measurable_zeroEvent p)),
    gaussianRegressionLaw_apply hσ P 0 (hs.inter (measurable_zeroEvent p))]
  apply lintegral_congr
  intro x
  by_cases hx : x = 0
  · simp [hx,linearRegressionPredictor]
  · have he : Prod.mk x ⁻¹' (s ∩ zeroEvent p) = ∅ := by
      ext y
      simp [zeroEvent,hx]
    rw [he,measure_empty,measure_empty]

theorem mass_zero (hσ : 0 < σ) (θ : E p) :
    gaussianRegressionLaw P σ θ (zeroEvent p) = P {0} := by
  rw [gaussianRegressionLaw_apply hσ P θ (measurable_zeroEvent _)]
  have he (x : E p) : gaussianLocationLaw (linearRegressionPredictor x θ) σ
      (Prod.mk x ⁻¹' zeroEvent p) = ({0} : Set (E p)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x = 0
    · have h : Prod.mk x ⁻¹' zeroEvent p = Set.univ := by ext; simp [zeroEvent,hx]
      rw [h]; simp [hx]
    · have h : Prod.mk x ⁻¹' zeroEvent p = ∅ := by ext; simp [zeroEvent,hx]
      rw [h]; simp [hx]
  simp_rw [he]
  rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,one_mul]

open scoped Matrix MatrixOrder Matrix.Norms.Elementwise
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- A centered law realizing any prescribed positive semidefinite
second moment, including singular matrices. -/
def canonical (S : Mat) :=
  (stdGaussian (E p)).map ((operatorMatrix p).symm (CFC.sqrt S))

instance (S : Mat) : IsProbabilityMeasure (canonical S) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem canonical_memLp (S : Mat) : MemLp id 2 (canonical S) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable (by fun_prop)).mpr
    ((standardGaussianScore p).memLp.continuousLinearMap_comp _)

theorem canonical_moment {S : Mat} (hS : S.PosSemidef) :
    designMoment (canonical S) = S := by
  let L := (operatorMatrix p).symm (CFC.sqrt S)
  have he : designMoment (canonical S) =
      operatorMatrix p (secondMoment (fun x => L ((standardGaussianScore p).toFun x))
        ((standardGaussianScore p).memLp.continuousLinearMap_comp L)) := by
    ext i j
    rw [secondMoment_matrix_apply]
    change (∫ x, x i * x j ∂(stdGaussian (E p)).map L) = _
    rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    rfl
  have ht : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [he,secondMoment_linearMap _ (standardGaussianScore p).memLp L,secondMoment_score,standardGaussianScore_fisher,
    operatorMatrix_comp,operatorMatrix_comp,operatorMatrix_adjoint,
    show operatorMatrix p L = CFC.sqrt S from (operatorMatrix p).apply_symm_apply _,
    show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 from LinearMap.toMatrix_id _,
    Matrix.one_mul,ht,CFC.sqrt_mul_sqrt_self _ hS.nonneg]

theorem canonical_centered (S : Mat) : (∫ x, x ∂canonical S) = 0 := by
  let L := (operatorMatrix p).symm (CFC.sqrt S)
  change (∫ x, x ∂(stdGaussian (E p)).map L) = _
  rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    L.integral_comp_id_comm IsGaussian.integrable_id,integral_id_stdGaussian,map_zero]

include hP in
theorem centered [IsProbabilityMeasure P] (hc : (∫ x, x ∂P) = 0) (m : ℕ) :
    (∫ x, x ∂law P m) = 0 := by
  have hi : Integrable (fun x => x) (rescaled P m) :=
    (rescaled_memLp hP m).integrable (by norm_num)
  rw [law, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_dirac,
    integral_smul_measure, rescaled, integral_map (by fun_prop) (by fun_prop),
    integral_smul,hc,smul_zero,smul_zero,smul_zero,add_zero]

end RareDesign
end FormalDP
end
