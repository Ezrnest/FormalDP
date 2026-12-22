import FormalDP.Papers.FederatedVanTrees.Allocation.CommutingDesign
import FormalDP.LinearAlgebra.JointDiagonalization
import FormalDP.Papers.FederatedVanTrees.Allocation.TargetRelevance

/-!
# Examples of information geometry in Section III

Two isotropic clients can have a continuum of optimal allocations
with the same aggregate information. The projections before Corollary III.7 have equal rank but cannot be
put in the same diagonal basis. At trace budget one a client can still
split the budget over both directions in its plane.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace InformationExamples
local notation "Plane" => Matrix (Fin 3) (Fin 3) ℝ

def P₁ : Plane := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
def P₂ : Plane := !![1/2, 0, 1/2; 0, 1, 0; 1/2, 0, 1/2]

theorem plane_projections :
    P₁.IsHermitian ∧ P₁ * P₁ = P₁ ∧ P₂.IsHermitian ∧ P₂ * P₂ = P₂ := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P₁,P₂,Matrix.mul_apply,Fin.sum_univ_succ]

/-- Images of the two projections are the coordinate plane and the
plane spanned by e₂ and (e₁+e₃)/√2, respectively. -/
theorem plane_ranges (x : Fin 3 → ℝ) :
    (x ∈ Set.range P₁.mulVec ↔ x 2 = 0) ∧ (x ∈ Set.range P₂.mulVec ↔ x 0 = x 2) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨y,rfl⟩
    simp [P₁,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · intro hx
    refine ⟨x,?_⟩
    funext j
    fin_cases j <;> simp [P₁,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hx]
  · rintro ⟨y,rfl⟩
    simp [P₂,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · intro hx
    refine ⟨x,?_⟩
    funext j
    fin_cases j <;> simp [P₂,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hx] <;> ring

theorem plane_ranks : P₁.rank = 2 ∧ P₂.rank = 2 := by
  obtain ⟨_,h₁,_,h₂⟩ := plane_projections
  have ha := (projection_trace h₁).symm
  have hb := (projection_trace h₂).symm
  have htrace : P₁.trace = 2 ∧ P₂.trace = 2 := by
    norm_num [P₁,P₂,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  constructor
  · exact_mod_cast ha.trans htrace.1
  · exact_mod_cast hb.trans htrace.2

theorem plane_noncommuting {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ Commute (a • P₁) (b • P₂) := by
  intro hc
  have h := congrArg (fun M : Plane => M 0 2) hc.eq
  norm_num [P₁,P₂,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_succ] at h
  change a * (b * (1/2)) = b * (1/2) * 0 + b * (1/2) * 0 at h
  rw [mul_zero,add_zero] at h
  exact (mul_ne_zero ha (mul_ne_zero hb (by norm_num : (1 / 2 : ℝ) ≠ 0))) h

theorem no_common_basis {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ∃ U : Plane, Uᴴ * U = 1 ∧ ∃ x y,
      Uᴴ * (a • P₁) * U = Matrix.diagonal x ∧ Uᴴ * (b • P₂) * U = Matrix.diagonal y := by
  rintro ⟨U,hu,x,y,hx,hy⟩
  exact plane_noncommuting ha hb (commute_of_common_diagonal hu hx hy)

/-- Trace one counts effective directions. It does not impose rank one. -/
theorem split_plane (P : Plane) (hp : P = P₁ ∨ P = P₂) :
    let B := (1/2 : ℝ) • P
    B ∈ spectralAllocations P 1 ∧ B.trace = 1 ∧ B.rank = 2 := by
  intro B
  obtain ⟨h₁,e₁,h₂,e₂⟩ := plane_projections
  have hi : P.IsHermitian ∧ P * P = P ∧ P.rank = 2 := by
    rcases hp with rfl|rfl
    · exact ⟨h₁,e₁,plane_ranks.1⟩
    · exact ⟨h₂,e₂,plane_ranks.2⟩
  have ht : B.trace = 1 := by
    rw [show B = (1/2 : ℝ) • P from rfl, Matrix.trace_smul, projection_trace hi.2.1, hi.2.2]
    norm_num
  have hb : B.PosSemidef := (projection_bounds hi.1 hi.2.1).1.smul (by norm_num : (0:ℝ) ≤ 1/2)
  have he : P - B = B := by
    dsimp only [B]
    module
  refine ⟨⟨hb,he.symm ▸ hb,ht.le⟩,ht,?_⟩
  have he' : (2 : ℝ) • (1 : Plane) * B = P := by
    rw [Matrix.smul_mul, one_mul, show B = (1/2 : ℝ) • P from rfl,smul_smul]
    norm_num
  have ha : P * B = B := by rw [show B = (1/2 : ℝ) • P from rfl,Matrix.mul_smul,hi.2.1]
  rw [← hi.2.2]
  exact le_antisymm (ha ▸ Matrix.rank_mul_le_left P B) (he' ▸ Matrix.rank_mul_le_right _ B)

section Isotropic
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) [IsProbabilityMeasure π]

/-- Two isotropic clients, each with a single record and trace budget one. -/
def pairProblem (r : ℝ) : AllocationData Θ (Fin 2) 2 where
  prior := π
  probability := inferInstance
  J₀ := r • (1 : Mat)
  J _ _ := 1
  psd _ _ := Matrix.PosSemidef.one
  measurable _ := stronglyMeasurable_const
  integrable _ := integrable_const _
  n _ := 1
  ρ _ := Real.log 2 / 2
  nonneg _ := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

theorem pair_budget (r : ℝ) (i : Fin 2) : (pairProblem π r).budget i = 1 := by
  norm_num [AllocationData.budget,pairProblem,show 2 * (Real.log 2 / 2) = Real.log 2 by ring,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The diagonal weights are (t,1−t) and (1−t,t), respectively. -/
def pairSplit (t : ℝ) (_ : Θ) (i : Fin 2) : Mat :=
  Matrix.diagonal (fun j => if i = j then t else 1 - t)

theorem pair_feasible (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pairSplit t ∈ (pairProblem π r).feasible := by
  intro i
  refine ⟨stronglyMeasurable_const,fun θ => ?_⟩
  have hp : informationProjection ((pairProblem π r).psd θ i) = 1 := by
    change (1 : Mat) * rangeInverse Matrix.PosDef.one.isHermitian = 1
    rw [rangeInverse_eq_inv Matrix.PosDef.one, one_mul]
    simp
  change pairSplit t θ i ∈ spectralAllocations _ ((pairProblem π r).budget i)
  rw [hp, pair_budget, pairSplit]
  have hw (j : Fin 2) : (if i = j then t else 1 - t) ∈ Set.Icc (0:ℝ) 1 := by
    split
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨Matrix.PosSemidef.diagonal (fun j => (hw j).1),?_,?_⟩
  · rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun j => sub_nonneg.mpr (hw j).2
  · rw [Matrix.trace_diagonal,Fin.sum_univ_two]
    fin_cases i <;> simp

/-- All the splits are optimal for the very same isotropic problem. -/
theorem pair_optimal {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := pairProblem π r
    ∀ A ∈ D.feasible, Matrix.trace (D.total (pairSplit t))⁻¹ ≤ Matrix.trace (D.total A)⁻¹ := by
  intro D
  have hb : pairSplit t ∈ D.feasible := pair_feasible π r ht
  have hj : D.J₀ = r • (1 : Mat) := rfl
  have he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = (1:ℝ) • (1 : Mat) :=
    Filter.Eventually.of_forall fun _ _ => (one_smul ℝ (1 : Mat)).symm
  apply (D.isotropic_optimal_iff (by decide) hr hj (fun _ => 1)
    (fun _ => zero_le_one) he hb).mpr
  rw [D.total_average (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) he
    (fun _ => Matrix.PosSemidef.one) hb, hj]
  have hi : D.prior = π := rfl
  have hτ : ∀ i, D.budget i = 1 := pair_budget π r
  simp only [CFC.sqrt_one,Matrix.one_mul,Matrix.mul_one,one_smul,hi,hτ,Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairSplit, Matrix.smul_apply]

omit [MeasurableSpace Θ] in
theorem pair_scalar_iff (t : ℝ) (θ : Θ) (i : Fin 2) :
    (∃ c : ℝ, pairSplit t θ i = c • (1 : Mat)) ↔ t = 1 / 2 := by
  constructor
  · rintro ⟨c,hc⟩
    have h₀ := congrArg (fun A : Mat => A 0 0) hc
    have h₁ := congrArg (fun A : Mat => A 1 1) hc
    fin_cases i <;> simp [pairSplit] at h₀ h₁ <;> linarith
  · rintro rfl
    refine ⟨1/2,?_⟩
    ext j k
    by_cases h : j = k
    · subst k
      norm_num [pairSplit]
    · simp [pairSplit,h]

end Isotropic

section Contrast
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
def first : Mat := !![1, 0; 0, 0]
def second : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

theorem first_orthogonal_second (c : ℝ) :
    (c • first).trace = c ∧ c • first * secondᵀ = 0 := by
  constructor
  · simp [first,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [first,second,Matrix.mul_apply,Fin.sum_univ_two]

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] (D : AllocationData Θ ι 2)
    (c : Θ → ι → ℝ) (hc : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c θ i • first)
include hc

/-- Last example in Section III for a diagonal prior. Regardless of
how large the client traces are, the second coordinate keeps its prior value. -/
theorem second_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : D.J₀ = Matrix.diagonal ![x,y]) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss second B)) = ENNReal.ofReal y⁻¹ := by
  have hp : D.J₀.PosDef := by
    rw [he]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [hx,hy]
  have hi : D.J₀⁻¹ = Matrix.diagonal ![x⁻¹,y⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [he,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx.ne',hy.ne']
  have ht : (second * D.J₀⁻¹ * secondᵀ).trace = y⁻¹ := by
    simp [hi,second,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct]
  refine Eq.trans ((D.prior_only_iff hp second).mpr ?_) (congrArg ENNReal.ofReal ht)
  filter_upwards [hc] with θ hθ i _
  rw [hθ,hi]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [first,second,Matrix.mul_apply,Fin.sum_univ_two]

/-- Without the prior alignment the same raw client matrices can
strictly change the allocation value. This is a statement about the
matrix optimization alone. -/
theorem coupled_prior (he : D.J₀ = !![2, 1; 1, 2])
    (h : ∃ᵐ θ ∂D.prior, ∃ i, 0 < D.budget i ∧ c θ i ≠ 0) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss second B)) < ENNReal.ofReal (2/3) := by
  have hp : D.J₀.PosDef := by
    have h₀ : D.J₀ = 1 + Matrix.vecMulVec ![1,1] (star ![1,1]) := by
      rw [he]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec,Matrix.one_apply]
    rw [h₀]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star _)
  have hi : D.J₀⁻¹ = !![2/3, -1/3; -1/3, 2/3] := by
    apply Matrix.inv_eq_right_inv
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have ht : (second * D.J₀⁻¹ * secondᵀ).trace = 2/3 := by
    norm_num [hi,second,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  refine lt_of_lt_of_eq (D.strict_of_relevant hp second ?_) (congrArg ENNReal.ofReal ht)
  intro hn
  apply h
  filter_upwards [hc,hn] with θ hθ hn
  rintro ⟨i,hi',hc'⟩
  apply hn
  refine ⟨i,hi',?_⟩
  rw [hθ,hi]
  intro hz
  have ha := congrArg (fun A : Matrix (Fin 2) (Fin 1) ℝ => A 0 0) hz
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.zero_apply,
    Fin.sum_univ_two] at ha
  norm_num [first,second] at ha
  exact hc' ha

end Contrast

end InformationExamples
end FormalDP
end
