import FormalDP.Analysis.IntervalHistogram
import FormalDP.Statistics.Models.SobolevWeak

/-!
# Regression coefficients and equal-bin approximation

For the uniform design the normalized indicators are orthonormal, and
the reconstructed population coefficients give each bin average.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open TrigonometricSystem Sobolev
namespace OrthonormalFeatures
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    (V : OrthonormalFeatures μ p) (f : RegressionFunction μ)

def coefficients : E p := V.synthesis.adjoint f.toLp

theorem coefficients_norm : ‖V.coefficients f‖ ≤ ‖f.toLp‖ := by
  simpa only [coefficients,sub_zero,toLp_regression,map_zero] using V.loss 0 f.toLp

theorem coefficient (j : Fin p) :
    V.coefficients f j = ∫ x, V.v x j * f.eval x ∂μ := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ j
  rw [coefficients,← EuclideanSpace.inner_basisFun_real,ContinuousLinearMap.adjoint_inner_left,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.memLp.coeFn_toLp,(V.memLp.inner_const (𝕜 := ℝ) e).coeFn_toLp] with x hf he
  change ⟪f.memLp.toLp _ x,(V.memLp.inner_const (𝕜 := ℝ) e).toLp _ x⟫ = _
  rw [hf,he,Real.inner_apply]
  simp only [e,EuclideanSpace.inner_basisFun_real]
  exact mul_comm _ _

/-- Projection error and estimation error use the same L² norm. -/
theorem reconstruction_error (b : E p) :
    ‖V.synthesis b - f.toLp‖^2 =
      ‖b - V.coefficients f‖^2 + ‖V.synthesis (V.coefficients f) - f.toLp‖^2 := by
  rw [norm_sub_sq_real,V.norm_synthesis,← ContinuousLinearMap.adjoint_inner_right,
    norm_sub_sq_real,norm_sub_sq_real,V.norm_synthesis,← ContinuousLinearMap.adjoint_inner_right]
  unfold coefficients
  rw [real_inner_self_eq_norm_sq]
  ring

end OrthonormalFeatures
namespace IntervalHistogram
variable {p : ℕ} [NeZero p]

def vector (p : ℕ) [NeZero p] (x : Box 1) : E p :=
  Real.sqrt p • EuclideanSpace.basisFun (Fin p) ℝ (index p x)

theorem vector_apply (x : Box 1) (j : Fin p) :
    vector p x j = if index p x = j then Real.sqrt p else 0 := by
  by_cases hx : index p x = j <;> simp [vector,EuclideanSpace.basisFun_apply,hx,Ne.symm]

theorem norm_vector (p : ℕ) [NeZero p] (x : Box 1) : ‖vector p x‖ = Real.sqrt p := by
  rw [vector,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),OrthonormalBasis.norm_eq_one,
    mul_one]

def features (p : ℕ) [NeZero p] : OrthonormalFeatures (uniform 1) p where
  v := vector p
  measurable := (measurable_of_finite (fun j => Real.sqrt p •
    EuclideanSpace.basisFun (Fin p) ℝ j)).comp (measurable_index p)
  memLp := MemLp.of_bound ((measurable_of_finite (fun j => Real.sqrt p •
    EuclideanSpace.basisFun (Fin p) ℝ j)).comp (measurable_index p)).aestronglyMeasurable
      (Real.sqrt p) (ae_of_all _ fun x => (norm_vector p x).le)
  orthonormal := by
    intro i j
    have hp := NeZero.pos p
    have he : (fun x => vector p x i * vector p x j) =
        (cell i).indicator (fun _ => if i = j then (p:ℝ) else 0) := by
      funext x
      by_cases h : index p x = i
      · simp [cell,vector_apply,h,Real.mul_self_sqrt]
      · simp [cell,vector_apply,h]
    rw [he,integral_indicator (measurable_cell _),setIntegral_const,mass,smul_eq_mul]
    split <;> simp [hp.ne']

theorem coefficient (f : RegressionFunction (uniform 1)) (j : Fin p) :
    (features p).coefficients f j = Real.sqrt p * ∫ x in cell j, f.eval x ∂uniform 1 := by
  rw [OrthonormalFeatures.coefficient,← integral_indicator (measurable_cell _),
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : index p x = j <;> simp [features,cell,vector_apply,h]

theorem synthesis (p : ℕ) [NeZero p] (f : RegressionFunction (uniform 1)) (x : Box 1) :
    ((features p).regression ((features p).coefficients f)).eval x = average p f.eval x := by
  change ⟪vector p x,(features p).coefficients f⟫ = _
  rw [real_inner_comm,vector,inner_smul_right,EuclideanSpace.inner_basisFun_real,coefficient,
    ← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rfl

theorem approximation (p : ℕ) [NeZero p] {α : ℝ} (hα : 0 ≤ α)
    (f : RegressionFunction (uniform 1)) :
    ENNReal.ofReal (‖(features p).synthesis ((features p).coefficients f) - f.toLp‖^2) ≤
      ENNReal.ofReal ((p:ℝ)^(-(2*α))) * gagliardo α f.eval := by
  let g := (features p).regression ((features p).coefficients f)
  change ENNReal.ofReal (‖g.toLp - f.toLp‖^2) ≤ _
  rw [real_l2_norm_sq,ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp (g.toLp - f.toLp)).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (error p f.memLp hα)
  filter_upwards [Lp.coeFn_sub g.toLp f.toLp,g.memLp.coeFn_toLp,f.memLp.coeFn_toLp] with x hs hg hf
  rw [hs,Pi.sub_apply]
  change ENNReal.ofReal ((g.memLp.toLp _ x - f.memLp.toLp _ x)^2) = _
  rw [hg,hf,show g.eval x = _ from synthesis p f x]

end IntervalHistogram

namespace Sobolev
variable {d : ℕ} {α R : ℝ}

theorem weak_fractional {f : RegressionFunction (uniform d)} (hα : 0 < α) (hα' : α < 1)
    (hf : f ∈ weakBall d α R) : gagliardo α f.eval ≤ ENNReal.ofReal (R^2) := by
  obtain ⟨_,D,hD,h⟩ := hf
  have he : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα'
  simp only [weakNormSq,remainder,he,zero_add,Finset.range_one,Finset.sum_singleton,multiIndices_zero,
    List.ofFn_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    pow_zero,one_smul,if_true,Nat.cast_zero,sub_zero,hD.1,derivativeEnergy,ite_eq_right hα.ne'] at h
  exact le_trans (le_add_left le_rfl) h

theorem histogram_error (p : ℕ) [NeZero p] (hα : 0 < α) (hα' : α < 1)
    {f : RegressionFunction (uniform 1)} (hf : f ∈ weakBall 1 α R) :
    let V := IntervalHistogram.features p
    ‖V.synthesis (V.coefficients f) - f.toLp‖^2 ≤ (p:ℝ)^(-(2*α)) * R^2 := by
  have h := (IntervalHistogram.approximation p hα.le f).trans
    (mul_le_mul_right (weak_fractional hα hα' hf) _)
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

end Sobolev
end FormalDP
end
