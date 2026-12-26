import FormalDP.Statistics.VanTrees.InvisibleSubspace
import FormalDP.Papers.FederatedVanTrees.Regression.HomogeneousGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sample size and dimension in IV.2, IV.4 and IV.5

The fitted values in a realized data set are a linear map of rank at
most the number of records. A common cube prior lets us exploit this
obstruction even if no direction is invisible for the population design.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open scoped Matrix
open CosinePrior Filter
namespace FedGaussian
variable {p r : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
local notation "Row" => E p × E 1

private def regSeed (σ : ι → ℝ) : Measure ((i : ι) → Dataset (E p × E 1) (n i)) :=
  Measure.pi fun i => Measure.pi fun j =>
    (P i j).prod (gaussianLocationLaw (0 : E 1) (σ i))

private def regLine (θ : E p) (z : Row) : Row :=
  (z.1, linearRegressionPredictor z.1 θ + z.2)

private def regRead (n : ι → ℕ) (θ : E p) (z : (i : ι) → Dataset (E p × E 1) (n i)) :
    (i : ι) → Dataset (E p × E 1) (n i) := fun i j => regLine θ (z i j)

include hσ in
private theorem regSeed_map (θ : E p) :
    (regSeed P σ).map (regRead n θ) = Measure.pi (regressionLaw P σ θ) := by
  let Q (i : ι) (j : Fin (n i)) := (P i j).prod (gaussianLocationLaw (0 : E 1) (σ i))
  have hl : Measurable (regLine θ) := by
    unfold regLine
    simp only [linearRegressionPredictor,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    fun_prop
  let A (i : ι) (z : Dataset Row (n i)) : Dataset Row (n i) := fun j => regLine θ (z j)
  have hA (i : ι) : Measurable (A i) :=
    Measurable.of_eval fun j => hl.comp (measurable_pi_apply j)
  haveI hp (i : ι) : IsProbabilityMeasure ((Measure.pi (Q i)).map (A i)) :=
    (Measure.isProbabilityMeasure_map_iff (hA i).aemeasurable).mpr inferInstance
  refine (Measure.pi_map_pi (μ := fun i => Measure.pi (Q i)) (f := A)
    (fun i => (hA i).aemeasurable)).trans ?_
  apply congrArg Measure.pi
  funext i
  haveI hp' (j : Fin (n i)) : IsProbabilityMeasure ((Q i j).map (regLine θ)) :=
    (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  refine (Measure.pi_map_pi (μ := Q i) (f := fun _ => regLine θ)
    (fun _ => hl.aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun j => (gaussianRegressionLaw_eq_map (hσ i) (P i j) θ).symm)

variable {Y : Type*} [MeasurableSpace Y]
    (K : Kernel ((i : ι) → Dataset (E p × E 1) (n i)) Y) [IsMarkovKernel K]
    (T : Y → E r) (hT : Measurable T)

include hσ hT in
/-- The submodel may have a different dimension from the recorded
design rows. The estimator can access the entire pooled sample. -/
theorem submodel_rank (L : E r →L[ℝ] E p) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (((r - ∑ i, n i : ℕ) : ℝ) / information a) ≤
      ⨆ θ ∈ cube r a, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2)
        ∂(Measure.pi (regressionLaw P σ (L θ))).bind K := by
  haveI : IsProbabilityMeasure (regSeed P σ) := by unfold regSeed; infer_instance
  let f (θ : E r) := regRead n (L θ)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f regRead regLine
    simp only [linearRegressionPredictor,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
    fun_prop
  let A (z : (i : ι) → Dataset (E p × E 1) (n i)) : E r →ₗ[ℝ] ((i : ι) → Fin (n i) → ℝ) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      ((innerSL ℝ (z i j).1).comp L).toLinearMap
  have hd : Module.finrank ℝ ((i : ι) → Fin (n i) → ℝ) = ∑ i, n i := by
    rw [Module.finrank_pi_fintype]
    simp
  simp_rw [← regSeed_map P hσ,← hd]
  refine InvisibleSubspace.measurements (regSeed P σ) ha f hf K T hT A
    (Filter.Eventually.of_forall fun z θ b hb => ?_)
  funext i j
  have hz : ⟪(z i j).1,L b⟫ = 0 := congrFun (congrFun hb i) j
  simp only [f,regRead,regLine,linearRegressionPredictor,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,map_add,hz,zero_smul,add_zero]

include hσ in
theorem pooled_regression_rank {a : ℝ} (ha : 0 < a) (T : Y → E p) (hT : Measurable T) :
    ENNReal.ofReal (((p - ∑ i, n i : ℕ) : ℝ) / information a) ≤
      ⨆ θ ∈ cube p a, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2)
        ∂(Measure.pi (regressionLaw P σ θ)).bind K :=
  submodel_rank P hσ K T hT (ContinuousLinearMap.id ℝ _) ha

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : ι → ℝ)
include hσ

/-- A complementary lower bound to IV.2 and IV.4, valid even when
the design second moments are perfectly conditioned. -/
theorem regression_rank :
    ENNReal.ofReal (((p - ∑ i, n i : ℕ) : ℝ) / Real.pi^2) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p 1) (regressionLaw P σ) id := by
  refine le_iInf fun M => ?_
  simpa only [information,one_pow,div_one,InteractiveEstimator.risk,id] using pooled_regression_rank P hσ
    (M.protocol.releaseKernel M.rounds) one_pos M.read M.measurable

/-- Target-coordinate version on the unit ball of IV.5. -/
theorem target_rank (L : E r →L[ℝ] E p) (hr : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    ENNReal.ofReal (((r - ∑ i, n i : ℕ) : ℝ) / (r * Real.pi^2)) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let a := (Real.sqrt r)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hi : information a = (r : ℝ) * Real.pi^2 := by
    unfold information a
    rw [inv_pow,Real.sq_sqrt hr'.le,div_inv_eq_mul,mul_comm]
  have hm : Set.MapsTo L (cube r a) (Metric.closedBall 0 1) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, norm_of_orthonormal L hL]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    refine (norm_sq_le r a hu).trans_eq ?_
    rw [show a = (Real.sqrt r)⁻¹ from rfl,inv_pow,Real.sq_sqrt hr'.le,mul_inv_cancel₀ hr'.ne']
  rw [← hi]
  refine le_iInf fun M => le_trans (submodel_rank P hσ
    (M.protocol.releaseKernel M.rounds) M.read M.measurable L ha) ?_
  refine iSup₂_le fun θ hθ => le_iSup_of_le (L θ) (le_iSup_of_le (hm hθ) ?_)
  rw [adjoint_leftInverse_of_orthonormal L hL θ]
  exact le_rfl

/-- The lower bound applies to the original ambient estimator class. -/
theorem target_rank_ambient (L : E r →L[ℝ] E p) (hr : 0 < r)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    ENNReal.ofReal (((r - ∑ i, n i : ℕ) : ℝ) / (r * Real.pi^2)) ≤
      projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ
        (Metric.closedBall 0 1) (regressionLaw P σ) L.adjoint := by
  rw [projectedMinimaxRisk_eq _ _ _ _ L hL]
  exact target_rank P hσ ρ L hr hL

end FedGaussian

namespace FedGaussian
open FedRate

theorem standard_moment (d : ℕ) :
    designMoment (stdGaussian (E d)) = 1 := by
  have he : designMoment (stdGaussian (E d)) =
      operatorMatrix d (fisherInformation (standardGaussianScore d)) := by
    ext i j
    rw [← secondMoment_score,secondMoment_matrix_apply]
    rfl
  rw [he,standardGaussianScore_fisher]
  exact LinearMap.toMatrix_id _

theorem double_dimension {N : ℕ} (hN : 3 ≤ N) :
    homogeneous (2*N) 1 (2*N) 1 N 1 = 6 := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  rw [homogeneous,ite_eq_left ⟨by decide,by omega,one_pos⟩]
  push_cast
  rw [show 1 * (2 * (N:ℝ) / (1 * N) + (2 * N)^2 / (1 * 1 * (N:ℝ)^2)) = 6 by
    field_simp; ring]
  exact min_eq_right (by linarith)

/-- In the linear-regression row of `tab:known-rates-full-transcript`,
d = 2n makes the displayed rate six for unit noise and privacy. No
fixed logarithmic factor gives a matching upper bound, even for
standard Gaussian designs with known law and identity covariance. -/
theorem regression_no_match {C : ℝ} (hC : 0 < C) (s : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Measure (E (2*N)), IsProbabilityMeasure Q →
      ENNReal.ofReal (C * (Real.log N)^s * homogeneous (2*N) 1 (2*N) 1 N 1) <
      federatedMinimaxRisk (X := fun _ : Unit => E (2*N) × E 1)
        (fun _ => N) (fun _ => 1) (cube (2*N) 1)
        (regressionLaw (n := fun _ : Unit => N) (fun _ _ => Q) (fun _ => 1)) id := by
  have hp := Real.pi_pos
  have h := ((isLittleO_log_rpow_rpow_atTop s (one_pos : (0:ℝ) < 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < 1 / (12*C*Real.pi^2) by positivity)
  filter_upwards [h,eventually_ge_atTop (3:ℕ)] with N hN hn Q hQ
  have hu : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hu
  change ‖(Real.log N)^s‖ ≤ 1 / (12*C*Real.pi^2) * ‖(N:ℝ)^(1:ℝ)‖ at hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hu) _),Real.rpow_one,
    Real.norm_of_nonneg hn'.le] at hN
  have hh := regression_rank (n := fun _ : Unit => N) (fun _ _ => Q)
    (fun _ => one_pos) (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul,
    show 2*N - N = N by omega] at hh
  refine lt_of_lt_of_le ?_ hh
  rw [double_dimension hn,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc
    _ ≤ C * (1 / (12*C*Real.pi^2) * N) * 6 := by gcongr
    _ = (N:ℝ) / Real.pi^2 / 2 := by field_simp; ring
    _ < _ := half_lt_self (by positivity)

end FedGaussian
end FormalDP
end
