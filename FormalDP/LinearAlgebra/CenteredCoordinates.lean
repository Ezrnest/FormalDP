import FormalDP.LinearAlgebra.Operators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orthonormal coordinates on the sum-zero hyperplane

The frame is chosen once for each dimension. In particular it is
independent of all weights subsequently placed on a comparison graph.
-/

noncomputable section
open scoped Matrix RealInnerProductSpace
namespace FormalDP
namespace CenteredCoordinates
variable {p : ℕ}

def total (k : ℕ) : Module.Dual ℝ (E k) where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

def space (k : ℕ) := LinearMap.ker (total k)

theorem mem_space {k : ℕ} (x : E k) : x ∈ space k ↔ ∑ i, x i = 0 := Iff.rfl

theorem dimension (p : ℕ) : Module.finrank ℝ (space (p+1)) = p := by
  have hn : total (p+1) ≠ 0 := by
    intro he
    have hc := DFunLike.congr_fun he (WithLp.toLp 2 (fun _ => 1))
    simp [total] at hc
    exact (by positivity : (0 : ℝ) < p + 1).ne' hc
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  exact Nat.succ.inj h

def coordinates (p : ℕ) : E p ≃ₗᵢ[ℝ] (space (p+1)) :=
  ((stdOrthonormalBasis ℝ (space (p+1))).reindex (finCongr (dimension p))).repr.symm

def frame (p : ℕ) : E p →L[ℝ] E (p+1) :=
  (space (p+1)).subtypeL.comp (coordinates p).toLinearIsometry.toContinuousLinearMap

theorem frame_mem (x : E p) : frame p x ∈ space (p+1) := (coordinates p x).property

theorem frame_norm (x : E p) : ‖frame p x‖ = ‖x‖ := (coordinates p).norm_map x

theorem frame_left (x : E p) : (frame p).adjoint (frame p x) = x := by
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (coordinates p).inner_map_map y x

theorem frame_right {x : E (p+1)} (hx : x ∈ space (p+1)) :
    frame p ((frame p).adjoint x) = x := by
  obtain ⟨y,hy⟩ := (coordinates p).surjective ⟨x,hx⟩
  have he : frame p y = x := congrArg Subtype.val hy
  rw [← he, frame_left]

theorem frame_gram (p : ℕ) :
    (rectangularOperatorMatrix (frame p))ᵀ * rectangularOperatorMatrix (frame p) = 1 := by
  have he : gram (frame p) = ContinuousLinearMap.id ℝ (E p) := ContinuousLinearMap.ext frame_left
  rw [← operatorMatrix_rectangular_gram, he]
  exact LinearMap.toMatrix_id _

/-- A constant centered vector must vanish, including for one item. -/
theorem eq_zero_of_constant {x : E (p+1)} (hx : x ∈ space (p+1))
    (h : ∀ i j, x i = x j) : x = 0 := by
  have hc := (mem_space x).mp hx
  have h₀ : (p+1 : ℝ) * x 0 = 0 := by
    simpa only [h _ 0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one] using hc
  ext i
  exact (h i 0).trans ((mul_eq_zero.mp h₀).resolve_left (by positivity))

/-- Subtracting the arithmetic mean preserves every coordinate difference. -/
def center (x : E (p+1)) : E (p+1) :=
  WithLp.toLp 2 fun i => x i - (∑ j, x j) / ((p : ℝ) + 1)

theorem center_mem (x : E (p+1)) : center x ∈ space (p+1) := by
  rw [mem_space]
  simp only [center, WithLp.ofLp_toLp, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem center_sub (x : E (p+1)) (i j : Fin (p+1)) :
    center x i - center x j = x i - x j := sub_sub_sub_cancel_right _ _ _

end CenteredCoordinates
end FormalDP
end
