import FormalDP.Statistics.Models.Categorical.Model

/-!
# Statistics / Models / Categorical / Counts

Exact record-replacement identities for the finite categorical count vector.
These are combinatorial interfaces used by histogram mechanisms; they do not
assume a probability law or a privacy guarantee.
-/

noncomputable section

open scoped BigOperators

namespace FormalDP

variable {d n : ℕ}

/-! Each category indicator is either zero or one Euclidean basis vector. -/
theorem categoricalIndicatorVector_norm_le_one (a : Option (Fin d)) :
    ‖categoricalIndicatorVector a‖ ≤ 1 := by
  cases a with
  | none =>
      have hz : categoricalIndicatorVector (none : Option (Fin d)) = 0 := by
        ext i
        simp [categoricalIndicatorVector, categoricalIndicator]
      rw [hz]
      simp
  | some j =>
      have hbasis : categoricalIndicatorVector (some j) =
          EuclideanSpace.basisFun (Fin d) ℝ j := by
        ext i
        simp [categoricalIndicatorVector, categoricalIndicator,
          EuclideanSpace.basisFun_apply, eq_comm]
      rw [hbasis]
      simpa using (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one j

/-! A single replacement changes the nonbaseline count vector by the
corresponding difference of cell indicators. -/
theorem categoricalCountVector_update_sub
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (y : Option (Fin d)) :
    categoricalCountVector (Function.update S i y) - categoricalCountVector S =
      categoricalIndicatorVector y - categoricalIndicatorVector (S i) := by
  classical
  ext j
  have h := datasetCounts_update S i y (some j)
  have h' := congrArg (fun k : ℕ => (k : ℝ)) h
  norm_num [Nat.cast_add] at h'
  have h'' :
      (↑(datasetCounts (Function.update S i y) (some j)) : ℝ) +
          (if S i = some j then 1 else 0) =
        (if y = some j then 1 else 0) +
          (↑(datasetCounts S (some j)) : ℝ) := by
    simpa [add_comm] using h'
  simpa [categoricalCountVector, categoricalIndicatorVector, categoricalIndicator]
    using (sub_eq_sub_iff_add_eq_add).mpr h''

/-! A coarse but dimension-free sensitivity certificate follows immediately
from the replacement identity.  The sharper `sqrt 2` value is unnecessary for
the generic histogram interfaces and can be supplied by a later specialized
calibration. -/
theorem categoricalCountVector_update_norm_le_two
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (y : Option (Fin d)) :
    ‖categoricalCountVector (Function.update S i y) - categoricalCountVector S‖ ≤ 2 := by
  rw [categoricalCountVector_update_sub]
  calc
    ‖categoricalIndicatorVector y - categoricalIndicatorVector (S i)‖ ≤
        ‖categoricalIndicatorVector y‖ + ‖categoricalIndicatorVector (S i)‖ :=
      norm_sub_le _ _
    _ ≤ 2 := by
      have hy := categoricalIndicatorVector_norm_le_one y
      have hi := categoricalIndicatorVector_norm_le_one (S i)
      linarith

/-! The exact Euclidean geometry of a replacement is sharper: at most two
coordinates are changed, and distinct changed cells contribute orthogonal
unit vectors. -/
theorem categoricalCountVector_update_norm_le_sqrt_two
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (y : Option (Fin d)) :
    ‖categoricalCountVector (Function.update S i y) - categoricalCountVector S‖ ≤
      Real.sqrt 2 := by
  rw [categoricalCountVector_update_sub]
  cases y with
  | none =>
      cases h : S i with
      | none => simp [categoricalIndicatorVector, categoricalIndicator, h]
      | some j =>
          have hzero : categoricalIndicatorVector (none : Option (Fin d)) = 0 := by
            ext k
            simp [categoricalIndicatorVector, categoricalIndicator]
          have hbasis : categoricalIndicatorVector (some j) =
              EuclideanSpace.basisFun (Fin d) ℝ j := by
            ext k
            simp [categoricalIndicatorVector, categoricalIndicator,
              EuclideanSpace.basisFun_apply, eq_comm]
          rw [hzero, hbasis]
          have hnorm : ‖(EuclideanSpace.basisFun (Fin d) ℝ j : E d)‖ = 1 := by
            exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one j
          have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_nonneg 2]
          simpa [sub_zero, hnorm] using hsqrt
  | some j =>
      cases h : S i with
      | none =>
          have hzero : categoricalIndicatorVector (none : Option (Fin d)) = 0 := by
            ext k
            simp [categoricalIndicatorVector, categoricalIndicator]
          have hbasis : categoricalIndicatorVector (some j) =
              EuclideanSpace.basisFun (Fin d) ℝ j := by
            ext k
            simp [categoricalIndicatorVector, categoricalIndicator,
              EuclideanSpace.basisFun_apply, eq_comm]
          rw [hbasis, hzero]
          have hnorm : ‖(EuclideanSpace.basisFun (Fin d) ℝ j : E d)‖ = 1 := by
            exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one j
          have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_nonneg 2]
          simpa [sub_zero, hnorm] using hsqrt
      | some k =>
          by_cases hjk : j = k
          · subst k
            simp [categoricalIndicatorVector, categoricalIndicator, h]
          · have hbj : categoricalIndicatorVector (some j) =
                EuclideanSpace.basisFun (Fin d) ℝ j := by
              ext r
              simp [categoricalIndicatorVector, categoricalIndicator,
                EuclideanSpace.basisFun_apply, eq_comm]
            have hbk : categoricalIndicatorVector (some k) =
                EuclideanSpace.basisFun (Fin d) ℝ k := by
              ext r
              simp [categoricalIndicatorVector, categoricalIndicator,
                EuclideanSpace.basisFun_apply, eq_comm]
            rw [hbj, hbk]
            have hnormsq :
                ‖(EuclideanSpace.basisFun (Fin d) ℝ j : E d) -
                    EuclideanSpace.basisFun (Fin d) ℝ k‖ ^ 2 = 2 := by
              rw [← real_inner_self_eq_norm_sq]
              rw [inner_sub_sub_self]
              simp [EuclideanSpace.basisFun_inner,
                EuclideanSpace.inner_single_left,
                EuclideanSpace.inner_single_right, hjk]
              norm_num
            have hnormsq' :
                ‖(EuclideanSpace.single j 1 : E d) -
                    EuclideanSpace.single k 1‖ ^ 2 = 2 := by
              simpa only [EuclideanSpace.basisFun_apply] using hnormsq
            have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
              norm_num
            nlinarith [hnormsq', norm_nonneg
              ((EuclideanSpace.basisFun (Fin d) ℝ j : E d) -
                EuclideanSpace.basisFun (Fin d) ℝ k), Real.sqrt_nonneg 2]

/-! The upper bound is attained when a record moves between two distinct
cells.  This equality is useful when calibrating a joint histogram release;
it also records the exact displacement rather than only its norm bound. -/
theorem categoricalCountVector_update_norm_sq_eq_two_of_distinct
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (j k : Fin d)
    (hSi : S i = some k) (hjk : j ≠ k) :
    ‖categoricalCountVector (Function.update S i (some j)) -
        categoricalCountVector S‖ ^ 2 = 2 := by
  rw [categoricalCountVector_update_sub, hSi]
  have hbj : categoricalIndicatorVector (some j) =
      EuclideanSpace.basisFun (Fin d) ℝ j := by
    ext r
    simp [categoricalIndicatorVector, categoricalIndicator,
      EuclideanSpace.basisFun_apply, eq_comm]
  have hbk : categoricalIndicatorVector (some k) =
      EuclideanSpace.basisFun (Fin d) ℝ k := by
    ext r
    simp [categoricalIndicatorVector, categoricalIndicator,
      EuclideanSpace.basisFun_apply, eq_comm]
  rw [hbj, hbk]
  rw [← real_inner_self_eq_norm_sq]
  rw [inner_sub_sub_self]
  simp [EuclideanSpace.basisFun_inner,
    EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, hjk]
  norm_num

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {d n : ℕ}

/-! ## A coordinate of the nonbaseline histogram -/

/-- The `j`th nonbaseline histogram count, embedded into `ℝ`. -/
def categoricalCountCoordinate (j : Fin d) :
    Dataset (Option (Fin d)) n → ℝ :=
  fun S => categoricalCountVector S j

theorem categoricalCountCoordinate_measurable (j : Fin d) :
    Measurable (categoricalCountCoordinate (n := n) j) := by
  exact measurable_of_countable _

/-- The coordinate replacement identity inherited from the vector identity. -/
theorem categoricalCountCoordinate_update_sub
    (j : Fin d) (S : Dataset (Option (Fin d)) n) (i : Fin n)
    (y : Option (Fin d)) :
    categoricalCountCoordinate j (Function.update S i y) -
        categoricalCountCoordinate j S =
      (if y = some j then (1 : ℝ) else 0) -
        (if S i = some j then (1 : ℝ) else 0) := by
  have h := congrArg (fun v : E d => v j)
    (categoricalCountVector_update_sub S i y)
  simpa [categoricalCountCoordinate, categoricalIndicatorVector,
    categoricalIndicator] using h

theorem categoricalCountCoordinate_update_abs_le_one
    (j : Fin d) (S : Dataset (Option (Fin d)) n) (i : Fin n)
    (y : Option (Fin d)) :
    |categoricalCountCoordinate j (Function.update S i y) -
        categoricalCountCoordinate j S| ≤ 1 := by
  rw [categoricalCountCoordinate_update_sub]
  by_cases hy : y = some j <;> by_cases hS : S i = some j <;>
    simp [hy, hS]

/-- Every adjacent dataset pair changes one histogram coordinate by at most one. -/
theorem categoricalCountCoordinate_adjacent_sensitivity
    (j : Fin d) {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    |categoricalCountCoordinate j S - categoricalCountCoordinate j T| ≤ 1 := by
  obtain ⟨i, y, hy, rfl⟩ := (adjacent_iff_update S T).mp hST
  have h := categoricalCountCoordinate_update_abs_le_one j S i y
  simpa [abs_sub_comm] using h

/-! ## A profile-coordinate release -/

/-- The same histogram coordinate, read from an attainable full count profile. -/
def categoricalCountProfileCoordinate (j : Fin d) :
    DatasetCountProfile (Option (Fin d)) n → ℝ :=
  fun c => (c.val (some j) : ℝ)

theorem categoricalCountProfileCoordinate_measurable (j : Fin d) :
    Measurable (categoricalCountProfileCoordinate (n := n) j) := by
  exact measurable_of_countable _

theorem categoricalCountProfileCoordinate_dataset
    (j : Fin d) (S : Dataset (Option (Fin d)) n) :
    categoricalCountProfileCoordinate j (datasetCountProfile S) =
      categoricalCountCoordinate j S := by
  rfl

end FormalDP
end
