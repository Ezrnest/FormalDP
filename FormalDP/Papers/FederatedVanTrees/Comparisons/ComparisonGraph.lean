import FormalDP.LinearAlgebra.CenteredCoordinates
import FormalDP.Papers.FederatedVanTrees.Design.DirectionalDesign

/-!
# Weighted comparison graphs

An index represents one oriented comparison type at one client.
Repeated edges, edges of weight zero and even loops are harmless.
Connectedness means that a potential constant across every positive
edge is constant on the full vertex set.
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

abbrev Edge (p : ℕ) := Fin (p+1) × Fin (p+1)

def contrast (e : Edge p) : E (p+1) :=
  EuclideanSpace.basisFun (Fin (p+1)) ℝ e.1 - EuclideanSpace.basisFun (Fin (p+1)) ℝ e.2

theorem contrast_mem (e : Edge p) : contrast e ∈ space (p+1) := by
  rw [mem_space]
  simp [contrast, EuclideanSpace.basisFun_apply, Finset.sum_sub_distrib]

theorem contrast_inner (e : Edge p) (x : E (p+1)) :
    ⟪contrast e,x⟫ = x e.1 - x e.2 := by
  rw [real_inner_comm, contrast, inner_sub_right, EuclideanSpace.inner_basisFun_real,
    EuclideanSpace.inner_basisFun_real]

def profile (e : Edge p) : E p := (frame p).adjoint (contrast e)

theorem frame_profile (e : Edge p) : frame p (profile e) = contrast e :=
  frame_right (contrast_mem e)

theorem profile_inner (e : Edge p) (x : E p) :
    ⟪profile e,x⟫ = frame p x e.1 - frame p x e.2 := by
  rw [profile, ContinuousLinearMap.adjoint_inner_left, contrast_inner]

variable (e : ι → Edge p) (w : ι → ℝ)

def laplacian : Full := design (contrast ∘ e) w

def reduced : Small := design (profile ∘ e) w

def connected : Prop := ∀ f : Fin (p+1) → ℝ,
  (∀ i, 0 < w i → f (e i).1 = f (e i).2) → ∀ j k, f j = f k

theorem laplacian_eq :
    laplacian e w = rectangularOperatorMatrix (frame p) * reduced e w *
      (rectangularOperatorMatrix (frame p))ᵀ := by
  rw [reduced, design_map]
  simp only [Function.comp_apply, frame_profile]
  rfl

theorem reduced_eq :
    reduced e w = (rectangularOperatorMatrix (frame p))ᵀ * laplacian e w *
      rectangularOperatorMatrix (frame p) := by
  rw [laplacian_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_gram, Matrix.one_mul,
    Matrix.mul_assoc, frame_gram, Matrix.mul_one]

theorem laplacian_psd (hw : ∀ i, 0 ≤ w i) : (laplacian e w).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (directionMatrix_posSemidef _).smul (hw i)

theorem reduced_psd (hw : ∀ i, 0 ≤ w i) : (reduced e w).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (directionMatrix_posSemidef _).smul (hw i)

theorem energy (x : E (p+1)) :
    ⟪x, op (laplacian e w) x⟫ = ∑ i, w i * (x (e i).1 - x (e i).2)^2 := by
  simp only [laplacian, design_inner, Function.comp_apply, contrast_inner]

theorem reduced_energy (x : E p) :
    ⟪x, op (reduced e w) x⟫ = ⟪frame p x, op (laplacian e w) (frame p x)⟫ := by
  simp only [energy, reduced, design_inner, Function.comp_apply, profile_inner]

theorem connected_iff (hw : ∀ i, 0 ≤ w i) :
    connected e w ↔ (reduced e w).PosDef := by
  rw [← op_matrix (reduced e w), operatorMatrix_posDef_iff]
  have hs : PositiveSemidefinite (op (reduced e w)) :=
    (operatorMatrix_posSemidef_iff _).mp (by rw [op_matrix]; exact reduced_psd e w hw)
  constructor
  · intro h
    refine ⟨hs.1,fun x hx => ?_⟩
    rw [reduced_energy, energy]
    have hn : ∃ i, 0 < w i ∧ frame p x (e i).1 ≠ frame p x (e i).2 := by
      by_contra! h'
      have hz := eq_zero_of_constant (frame_mem x) (h (frame p x).ofLp h')
      exact hx (norm_eq_zero.mp (by rw [← frame_norm, hz, norm_zero]))
    obtain ⟨i,hi,hu⟩ := hn
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))⟩
  intro h f hf j k
  let y := WithLp.toLp 2 f
  let x := (frame p).adjoint (center y)
  have he : frame p x = center y := frame_right (center_mem y)
  have hz : x = 0 := by
    by_contra hn
    have hu := h.2 x hn
    rw [reduced_energy, energy, he] at hu
    apply hu.ne'
    apply Finset.sum_eq_zero
    intro i _
    rw [center_sub]
    rcases (hw i).eq_or_lt with h₀ | h₀
    · rw [← h₀, zero_mul]
    · simp [y, hf i h₀]
  apply sub_eq_zero.mp
  change y j - y k = 0
  rw [← center_sub, ← he, hz, map_zero, PiLp.zero_apply, PiLp.zero_apply, sub_self]

/-- Clients on a common edge contribute the sum of their precisions. -/
theorem grouped {q : ℕ} (a : ι × Fin q → ℝ) :
    laplacian (e ∘ Prod.fst) a = laplacian e (fun i => ∑ j, a (i,j)) := by
  simp only [laplacian, design, Fintype.sum_prod_type, Function.comp_apply,
    Finset.sum_smul]

theorem connected_grouped {q : ℕ} (a : ι × Fin q → ℝ) (ha : ∀ i, 0 ≤ a i) :
    connected (e ∘ Prod.fst) a ↔ connected e (fun i => ∑ j, a (i,j)) := by
  rw [connected_iff _ _ ha, connected_iff _ _ (fun i => Finset.sum_nonneg fun j _ => ha (i,j)),
    reduced_eq, reduced_eq e, grouped]

end ComparisonGraph
end FormalDP
end
