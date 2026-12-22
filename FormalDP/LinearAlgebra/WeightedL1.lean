import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positive weighted L¹ coordinates

Multiplication of coordinate i by πᵢ identifies the original weighted norm
∑ᵢ πᵢ |xᵢ| with an ordinary finite L¹ space. The inverse retains the
original coordinates; no comparison constant replaces this exact norm.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FormalDP

/-- Finite L¹ coordinates, used as the exact image of a positive weighted norm. -/
abbrev CoordinateL1 (m : ℕ) := PiLp 1 (fun _ : Fin m => ℝ)

/-- The full weighted L¹ norm in the original Euclidean coordinates. -/
def weightedCoordinateNorm {m : ℕ} (π : Fin m → ℝ) (x : E m) : ℝ :=
  ∑ i, π i * |x i|

/-- Exact weighted-coordinate identification, with inverse zᵢ ↦ zᵢ/πᵢ. -/
def weightedL1CoordinateEquiv {m : ℕ} (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) :
    E m ≃L[ℝ] CoordinateL1 m :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => WithLp.toLp 1 (fun i => π i * x i)
    invFun := fun z => WithLp.toLp 2 (fun i => z i / π i)
    left_inv := by
      intro x
      apply PiLp.ext
      intro i
      simp [(hπ i).ne']
    right_inv := by
      intro z
      apply PiLp.ext
      intro i
      change π i * (z i / π i) = z i
      field_simp [(hπ i).ne']
    map_add' := by
      intro x y
      apply PiLp.ext
      intro i
      change π i * (x i+y i) = π i*x i+π i*y i
      ring
    map_smul' := by
      intro a x
      apply PiLp.ext
      intro i
      change π i * (a*x i) = a*(π i*x i)
      ring }

@[simp] theorem weightedL1CoordinateEquiv_apply {m : ℕ}
    (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (x : E m) (i : Fin m) :
    weightedL1CoordinateEquiv π hπ x i = π i * x i := rfl

@[simp] theorem weightedL1CoordinateEquiv_symm_apply {m : ℕ}
    (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (z : CoordinateL1 m) (i : Fin m) :
    (weightedL1CoordinateEquiv π hπ).symm z i = z i / π i := rfl

theorem weightedL1CoordinateEquiv_norm {m : ℕ}
    (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (x : E m) :
    ‖weightedL1CoordinateEquiv π hπ x‖ = weightedCoordinateNorm π x := by
  rw [PiLp.norm_eq_of_L1]
  unfold weightedCoordinateNorm
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedL1CoordinateEquiv_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (hπ i)]

theorem weightedL1CoordinateEquiv_dist {m : ℕ}
    (π : Fin m → ℝ) (hπ : ∀ i, 0 < π i) (x y : E m) :
    dist (weightedL1CoordinateEquiv π hπ x) (weightedL1CoordinateEquiv π hπ y) =
      weightedCoordinateNorm π (x-y) := by
  rw [dist_eq_norm, ← map_sub, weightedL1CoordinateEquiv_norm]

/-- A coordinate line is isometric for the ordinary L¹ input distance. -/
theorem coordinateL1_single_dist {m : ℕ} (i : Fin m) (s t : ℝ) :
    dist (WithLp.toLp 1 (Pi.single i s) : CoordinateL1 m)
      (WithLp.toLp 1 (Pi.single i t)) = dist s t := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L1]
  rw [Finset.sum_eq_single i]
  · simp [dist_eq_norm]
  · intro j _ hj
    simp [hj]
  · simp

end FormalDP
