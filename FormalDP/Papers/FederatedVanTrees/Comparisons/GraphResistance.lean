import FormalDP.LinearAlgebra.OrthogonalCompression
import FormalDP.Papers.FederatedVanTrees.Comparisons.ComparisonGraph

/-!
# Effective resistance and the whitened score chart

The image of a cube in the whitened coordinates lies in the prescribed
score range. The largest resistance is taken over all observed edge
types, including edges whose clients have zero privacy weight.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional CenteredCoordinates
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι]
local notation "Full" => Matrix (Fin (p+1)) (Fin (p+1)) ℝ
local notation "Small" => Matrix (Fin p) (Fin p) ℝ
open CosinePrior
variable (e : ι → Edge p) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hg : connected e w)

def pseudoinverse := rangeInverse (laplacian_psd e w hw).isHermitian

include hg in
theorem pseudoinverse_eq :
    pseudoinverse e w hw = rectangularOperatorMatrix (frame p) * (reduced e w)⁻¹ *
      (rectangularOperatorMatrix (frame p))ᵀ :=
  rangeInverse_frame _ _ (frame_gram p) ((connected_iff e w hw).mp hg) (laplacian_eq e w)

include hg in
theorem trace_pseudoinverse :
    (pseudoinverse e w hw).trace = (reduced e w)⁻¹.trace := by
  rw [pseudoinverse_eq e w hw hg, Matrix.trace_mul_cycle, frame_gram, Matrix.one_mul]

def chart : E p →L[ℝ] E (p+1) := (frame p).comp (op (CFC.sqrt (reduced e w)⁻¹))

theorem chart_mem (x : E p) : chart e w x ∈ space (p+1) := frame_mem _

def vector (a : Edge p) : E p := (chart e w).adjoint (contrast a)

theorem vector_inner (a : Edge p) (x : E p) :
    ⟪vector e w a, x⟫ = chart e w x a.1 - chart e w x a.2 := by
  rw [vector, ContinuousLinearMap.adjoint_inner_left, contrast_inner]

theorem chart_matrix : rectangularOperatorMatrix (chart e w) =
    rectangularOperatorMatrix (frame p) * CFC.sqrt (reduced e w)⁻¹ := by
  rw [chart, rectangularOperatorMatrix_comp, show rectangularOperatorMatrix (op _) = _ from op_matrix _]

include hg in
theorem chart_covariance :
    rectangularOperatorMatrix (chart e w) * (rectangularOperatorMatrix (chart e w))ᵀ =
      pseudoinverse e w hw := by
  have hh := (connected_iff e w hw).mp hg
  rw [chart_matrix, Matrix.transpose_mul, inverseSqrt_symmetric, ← Matrix.mul_assoc,
    Matrix.mul_assoc (rectangularOperatorMatrix (frame p)) (CFC.sqrt _) (CFC.sqrt _),
    CFC.sqrt_mul_sqrt_self _ hh.inv.posSemidef.nonneg,
    pseudoinverse_eq e w hw hg]

include hw hg in
theorem whitened : design (vector e w ∘ e) w = 1 := by
  have he := design_map (chart e w).adjoint (contrast ∘ e) w
  rw [rectangularOperatorMatrix_adjoint, Matrix.transpose_transpose, chart_matrix,
    Matrix.transpose_mul, inverseSqrt_symmetric,
    ← laplacian] at he
  refine he.symm.trans ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (CFC.sqrt _) _ (laplacian e w),
    Matrix.mul_assoc (CFC.sqrt _) _ (rectangularOperatorMatrix (frame p)), ← reduced_eq]
  exact inverseSqrt_whitens ((connected_iff e w hw).mp hg)

def resistance (a : Edge p) : ℝ := ⟪contrast a, op (pseudoinverse e w hw) (contrast a)⟫

include hg in
theorem resistance_eq (a : Edge p) : resistance e w hw a = ‖vector e w a‖^2 := by
  have he : op (pseudoinverse e w hw) = (chart e w).comp (chart e w).adjoint := by
    apply (operatorMatrix (p+1)).injective
    rw [op_matrix, ← chart_covariance e w hw hg]
    have hm := operatorMatrix_rectangular_gram (chart e w).adjoint
    rw [rectangularOperatorMatrix_adjoint, Matrix.transpose_transpose, gram,
      ContinuousLinearMap.adjoint_adjoint] at hm
    exact hm.symm
  rw [resistance, he, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  rfl

include hg in
theorem sum_weight_resistance : ∑ i, w i * resistance e w hw (e i) = p := by
  have ht := design_trace (vector e w ∘ e) w
  rw [whitened e w hw hg, Matrix.trace_one, Fintype.card_fin] at ht
  simp only [resistance_eq e w hw hg]
  exact ht.symm

/-- For a centered vector the sum over unordered pairs is K times its
squared norm, where K is the vertex count. -/
theorem centered_pair_sum {x : E (p+1)} (hx : x ∈ space (p+1)) :
    (∑ a, ∑ b ∈ Finset.univ.filter (a < ·), (x a - x b)^2) = (p+1 : ℝ) * ‖x‖^2 := by
  let f (a b : Fin (p+1)) := if a < b then (x a - x b)^2 else 0
  have he (a b) : f a b + f b a = (x a - x b)^2 := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [f,h,h.not_gt]
    · simp [f]
    · simp [f,h,h.not_gt,sub_sq_comm (x a) (x b)]
  have hs : (∑ a, ∑ b, (x a - x b)^2) =
      (∑ a, ∑ b, f a b) + (∑ a, ∑ b, f a b) := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => f b a)]
  have hz := (mem_space x).mp hx
  have ht (a) : (∑ b, (x a - x b)^2) = (p+1 : ℝ) * x a^2 + ‖x‖^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hz, mul_zero, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      EuclideanSpace.real_norm_sq_eq]
  simp_rw [ht] at hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hs
  simp_rw [Finset.sum_filter]
  change (∑ a, ∑ b, f a b) = _
  linarith

include hg in
/-- IV.7. The trace is the sum of all unordered pair resistances divided
by the number of items. Pairs need not be observed edges. -/
theorem pair_resistance_trace :
    (∑ a, ∑ b ∈ Finset.univ.filter (a < ·), resistance e w hw (a,b)) =
      (p+1 : ℝ) * (pseudoinverse e w hw).trace := by
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hr (a c) : resistance e w hw (a,c) =
      ∑ j, (chart e w (b j) a - chart e w (b j) c)^2 := by
    rw [resistance_eq e w hw hg, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    have hj := vector_inner e w (a,c) (b j)
    rw [EuclideanSpace.inner_basisFun_real] at hj
    exact congrArg (· ^ 2) hj
  have ht : (pseudoinverse e w hw).trace = ∑ j, ‖chart e w (b j)‖^2 := by
    rw [← chart_covariance e w hw hg, Matrix.trace_mul_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.diag_apply, Matrix.mul_apply, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.transpose_apply, rectangularOperatorMatrix_apply, real_inner_comm,
      EuclideanSpace.inner_basisFun_real, sq]
  simp_rw [hr]
  rw [ht, Finset.mul_sum]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => centered_pair_sum (chart_mem e w (b j))


/-- Number of unordered pairs of distinct items, cast to the reals. -/
theorem unordered_pair_count (p : ℕ) :
    (∑ a : Fin (p+1), ((Finset.univ.filter (a < ·)).card : ℝ)) = (p+1 : ℝ) * p / 2 := by
  let f (a b : Fin (p+1)) : ℝ := if a < b then 1 else 0
  have he (a b) : f a b + f b a = 1 - if b = a then 1 else 0 := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [f,h,h.not_gt,h.ne']
    · simp [f]
    · simp [f,h,h.not_gt,h.ne]
  have hs : (∑ a : Fin (p+1), ∑ b, (1 - if b = a then (1 : ℝ) else 0)) =
      (∑ a, ∑ b, f a b) + (∑ a, ∑ b, f a b) := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => f b a)]
  have hf (a) : (∑ b, f a b) = ((Finset.univ.filter (a < ·)).card : ℝ) := by
    simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp [hf, Finset.sum_sub_distrib] at hs
  linarith

/-- Arithmetic mean over all unordered pairs, observed or unobserved. -/
def meanResistance :=
  (∑ a, ∑ b ∈ Finset.univ.filter (a < ·), resistance e w hw (a,b)) /
    ∑ a : Fin (p+1), ((Finset.univ.filter (a < ·)).card : ℝ)

include hg

/-- The factor relating the arithmetic mean to the normalized sum
immediately following IV.7 is 2/(K-1). -/
theorem meanResistance_eq (hp : 0 < p) :
    meanResistance e w hw = 2 * (pseudoinverse e w hw).trace / p := by
  rw [meanResistance,pair_resistance_trace e w hw hg,unordered_pair_count]
  field_simp

theorem meanResistance_eq_trace_iff (hp : 0 < p) :
    meanResistance e w hw = (pseudoinverse e w hw).trace ↔ p + 1 = 3 := by
  letI : NeZero p := ⟨hp.ne'⟩
  have ht : 0 < (pseudoinverse e w hw).trace := by
    rw [trace_pseudoinverse e w hw hg]
    exact ((connected_iff e w hw).mp hg).inv.trace_pos
  rw [meanResistance_eq e w hw hg hp,div_eq_iff (by positivity : (p : ℝ) ≠ 0),mul_comm 2,
    mul_right_inj' ht.ne']
  norm_cast
  omega

omit hg

section Grouping
variable {q : ℕ} (a : ι × Fin q → ℝ) (ha : ∀ i, 0 ≤ a i)
local notation "edgeWeight" => (fun i => ∑ j, a (i,j))
local notation "edgeNonneg" => (fun i => Finset.sum_nonneg fun j _ => ha (i,j))

theorem pseudoinverse_grouped :
    pseudoinverse (e ∘ Prod.fst) a ha = pseudoinverse e edgeWeight edgeNonneg := by
  unfold pseudoinverse
  generalize_proofs h h'
  revert h
  rw [grouped]
  intro _
  rfl

theorem resistance_grouped (b : Edge p) :
    resistance (e ∘ Prod.fst) a ha b = resistance e edgeWeight edgeNonneg b := by
  rw [resistance, resistance, pseudoinverse_grouped]

end Grouping


variable [Nonempty ι]

def maxResistance : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => resistance e w hw (e i)

/-- Grouping clients preserves the maximum even on edges of weight zero. -/
theorem maxResistance_grouped {q : ℕ} [NeZero q] (a : ι × Fin q → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    maxResistance (e ∘ Prod.fst) a ha =
      maxResistance e (fun i => ∑ j, a (i,j)) (fun i => Finset.sum_nonneg fun j _ => ha (i,j)) := by
  unfold maxResistance
  simp_rw [resistance_grouped]
  let r (i : ι) := resistance e (fun i => ∑ j, a (i,j))
    (fun i => Finset.sum_nonneg fun j _ => ha (i,j)) (e i)
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    exact Finset.le_sup' r (Finset.mem_univ i.1)
  apply Finset.sup'_le
  intro i _
  exact Finset.le_sup' (fun x : ι × Fin q => r x.1) (Finset.mem_univ (i, (0 : Fin q)))


theorem resistance_le (i : ι) : resistance e w hw (e i) ≤ maxResistance e w hw :=
  Finset.le_sup' (fun i => resistance e w hw (e i)) (Finset.mem_univ _)

include hg in
theorem maxResistance_pos (hp : 0 < p) : 0 < maxResistance e w hw := by
  by_contra! h
  have hu : ∑ i, w i * resistance e w hw (e i) ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i) ((resistance_le e w hw i).trans h)
  rw [sum_weight_resistance e w hw hg] at hu
  exact (by exact_mod_cast hp : (0 : ℝ) < p).not_ge hu


/-- The score vectors of IV.7, with the range condition on every edge. -/
def region (B : ℝ) : Set (E (p+1)) :=
  {x | x ∈ space (p+1) ∧ ∀ i, |x (e i).1 - x (e i).2| ≤ B}

def width (B : ℝ) : ℝ := B / Real.sqrt (p * maxResistance e w hw)

include hg in
theorem width_pos {B : ℝ} (hp : 0 < p) (hB : 0 < B) : 0 < width e w hw B := by
  have hr := maxResistance_pos e w hw hg hp
  unfold width
  positivity

include hg in
theorem width_information {B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    information (width e w hw B) = Real.pi^2 * (p * maxResistance e w hw / B^2) := by
  have hr := maxResistance_pos e w hw hg hp
  rw [information, width, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

include hg in
theorem chart_range {B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    Set.MapsTo (chart e w) (cube p (width e w hw B)) (region e B) := by
  intro x hx
  refine ⟨chart_mem e w x, fun i => ?_⟩
  have hr := maxResistance_pos e w hw hg hp
  have hv := resistance_le e w hw i
  rw [resistance_eq e w hw hg] at hv
  rw [← vector_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  apply (sq_le_sq₀ (by positivity) hB.le).mp
  rw [mul_pow]
  calc
    _ ≤ maxResistance e w hw * (p * width e w hw B ^ 2) :=
      mul_le_mul hv (norm_sq_le p _ hx) (sq_nonneg _) hr.le
    _ = B^2 := by rw [width, div_pow, Real.sq_sqrt (by positivity)]; field_simp

end ComparisonGraph
end FormalDP
end
