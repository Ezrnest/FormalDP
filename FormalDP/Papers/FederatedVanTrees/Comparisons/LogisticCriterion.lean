import FormalDP.Analysis.ConstrainedReadout
import FormalDP.Papers.FederatedVanTrees.Design.ScalarMessages

/-!
# Weighted logistic criterion in whitened coordinates

The bound depends only on the specified maximum edge difference.
All measured edges constrain the domain, including the zero-weight ones.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional
namespace LogisticCriterion
variable {B B₀ x y : ℝ}

/-- Explicit uniform lower bound for σ(t)(1−σ(t)) on [−B,B]. -/
def curvature (B : ℝ) := Real.exp (-B) / (1 + Real.exp B)^2

theorem curvature_pos (B : ℝ) : 0 < curvature B := by unfold curvature; positivity

theorem curvature_le (hx : |x| ≤ B) :
    curvature B ≤ logisticMean x * (1 - logisticMean x) := by
  calc
    _ ≤ Real.exp x / (1 + Real.exp x)^2 := by
      unfold curvature
      obtain ⟨hl,hu⟩ := abs_le.mp hx
      gcongr
    _ = _ := by unfold logisticMean; field_simp; ring

theorem increment (hx : |x| ≤ B) (hy : |y| ≤ B) :
    curvature B * (x - y)^2 ≤ (logisticMean x - logisticMean y) * (x - y) := by
  have he := (convex_Icc (-B) B).mul_sub_le_image_sub_of_le_deriv
    logisticMean_continuous.continuousOn
    (fun z _ => (BinaryExperiment.logistic_deriv z).differentiableAt.differentiableWithinAt)
    (C := curvature B) (fun z hz => by
      rw [(BinaryExperiment.logistic_deriv z).deriv]
      have hz' : z ∈ Set.Icc (-B) B := interior_subset hz
      exact curvature_le (abs_le.mpr hz'))
  rw [sq, ← mul_assoc]
  rcases le_total y x with h | h
  · exact mul_le_mul_of_nonneg_right (he y (abs_le.mp hy) x (abs_le.mp hx) h) (sub_nonneg.mpr h)
  apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr h)
  linarith [he x (abs_le.mp hx) y (abs_le.mp hy) h]

variable {p : ℕ} {ι : Type*} [Fintype ι] (u : ι → E p) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : design u w = 1)

def domain (B : ℝ) : Set (E p) := {x | ∀ i, |⟪u i,x⟫| ≤ B}

omit [Fintype ι] in
theorem convex_domain (B : ℝ) : Convex ℝ (domain u B) := by
  intro x hx y hy a b ha hb he i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul, he, one_mul])

include hd in
theorem identity (t : E p) : ∑ i, w i * ⟪u i,t⟫^2 = ‖t‖^2 := by
  rw [← design_inner, hd]
  have hid : op (1 : Matrix (Fin p) (Fin p) ℝ) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [op_matrix]
    exact (LinearMap.toMatrix_id _).symm
  rw [hid, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]

include hw hd in
theorem compact_domain (B : ℝ) : IsCompact (domain u B) := by
  have hc : IsClosed (domain u B) := by
    rw [domain, Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le
      (continuous_const.inner continuous_id).abs continuous_const)
  apply (isCompact_closedBall (0 : E p) (Real.sqrt (∑ i, w i * B^2))).of_isClosed_subset hc
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)), ← identity u w hd]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((ht i).trans (le_abs_self B))) (hw i)

def objective (x : E p) := ∑ i, w i * logisticCumulant ⟪u i,x⟫

def gradientMap (x : E p) := combine u w (fun i => logisticMean ⟪u i,x⟫)

theorem derivative (x : E p) :
    HasFDerivAt (objective u w) (innerSL ℝ (gradientMap u w x)) x := by
  have hu (i : ι) : HasFDerivAt (fun z => w i * logisticCumulant ⟪u i,z⟫)
      ((w i * logisticMean ⟪u i,x⟫) • innerSL ℝ (u i)) x := by
    have he := ((logisticCumulant_hasDerivAt ⟪u i,x⟫).comp_hasFDerivAt x
      (innerSL ℝ (u i)).hasFDerivAt).const_mul (w i)
    rw [smul_smul] at he
    exact he
  unfold objective gradientMap combine
  rw [map_sum]
  simpa only [map_smul, star_trivial] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hu i))


include hw hd in
theorem strong (hB : B ≤ B₀) (x : E p) (hx : x ∈ domain u B) (t : E p) (ht : t ∈ domain u B) :
    curvature B₀ * ‖x - t‖^2 ≤ ⟪gradientMap u w x - gradientMap u w t,x - t⟫ := by
  rw [← identity u w hd, Finset.mul_sum]
  simp only [gradientMap, combine, inner_sub_left, sum_inner, real_inner_smul_left, inner_sub_right,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hu := mul_le_mul_of_nonneg_left (increment ((hx i).trans hB) ((ht i).trans hB)) (hw i)
  linear_combination hu

include hw hd in
/-- The selected point minimizes the weighted log-partition function
minus the linear term in the noisy comparison totals. -/
theorem readout (hb : 0 ≤ B) (hB : B ≤ B₀) :
    ∃ T : E p → E p, Measurable T ∧ ∀ y, T y ∈ domain u B ∧
      IsMinOn (fun z => objective u w z - ⟪y,z⟫) (domain u B) (T y) ∧
      ∀ t ∈ domain u B, ‖T y - t‖^2 ≤ (curvature B₀^2)⁻¹ * ‖y - gradientMap u w t‖^2 :=
  exists_measurable_constrained_readout _ _ (compact_domain u w hw hd B)
    ⟨0,fun _ => by simpa using hb⟩ (convex_domain u B) (derivative u w)
    (curvature_pos B₀) (strong u w hw hd hB)

end LogisticCriterion
end FormalDP
end
