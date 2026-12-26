import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition.Profile

/-!
# Gaussian coordinates of a finite partition

We construct the Gaussian coordinate map and discard unused labels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace Matrix

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {p m : ℕ}

/-! ## §9 The canonical coordinate map `T` of `G_𝒫`

`G_𝒫` is the push-forward of the library's categorical Gaussian along a
continuous linear coordinate map `T : E d →L[ℝ] dpPartitionProfileSpace d`.  This
section *constructs* the canonical `T` (`dpPartitionGaussianEmbedding`) instead of
taking it as a parameter.

**The two coordinate systems.**  The manuscript's `E_k = {x ∈ ℝᵏ : 1ᵀx = 0}` is
written in `Option (Fin d)` cell coordinates as `ω v`, where `v : Fin d → ℝ` are
the free (non-baseline) coordinates and the baseline coordinate is forced by the
zero-sum condition,
`(ω v)_none = −∑ᵢ vᵢ`, `(ω v)_{some i} = vᵢ` (`dpPartitionFullMassCoordinate`).
`dpPartitionFullMassCellsEquiv` proves that `ω` is a linear **equivalence**
`(Fin d → ℝ) ≃ₗ[ℝ] dpZeroSumCells d` — the full-mass ↔ free-coordinate
equivalence — and `dpPartitionFullMassMatrix` records its matrix, whose
non-baseline block is the identity (`dpPartitionFullMassMatrix_some`).

**Isometry.**  The transported manuscript norm on the free coordinates is
`dpPartitionFreeHalfNorm d v = ½(∑ᵢ|vᵢ| + |∑ᵢ vᵢ|) = ½‖ω v‖₁`, and the image
carries the manuscript's `E_k` metric:
`‖T v‖ = dpPartitionFreeHalfNorm d (free v)` (`dpPartitionGaussianEmbedding_isometry`),
`dist (T v) (T w) = dpPartitionFreeHalfNorm d (free (v − w))`
(`dpPartitionGaussianEmbedding_dist_eq`), and `T` is injective with trivial kernel
(`dpPartitionGaussianEmbedding_injective`).  This is an isometry for the
*transported* `E_k` norm, **not** for the Euclidean norm carried by `E d` (the
Gaussian parameter space); no Euclidean isometry is claimed (and none holds).

**Scaling.**  `T` is the `1/2`-scaled embedding, as required by the factor audit:
`dpPartitionGaussianEmbedding_two_smul_eq_raw` proves
`2 • T = dpPartitionRawGaussianEmbedding`, i.e. `(2 • T) v` is the *raw*
(un-halved) `L¹` class `dpPartitionRawCoordinate (ω v)` of the full-mass coordinate
vector.  This is the admissibility condition named by
`dpPartitionStateLaw_map_two_smul`, here instantiated as
`dpPartitionStateLaw_gaussianEmbedding_map_two_smul`. -/

/-- The raw full-mass coordinate vector `ω v` of the free coordinates `v`: the
baseline label `none` carries `−∑ᵢ vᵢ`, so that `∑_a ω v a = 0`
(`dpPartitionFullMassCoordinate_sum_zero`).  This is the manuscript's
`E_k = {x : 1ᵀx = 0}` in `Option (Fin d)` coordinates. -/
def dpPartitionFullMassCoordinate (d : ℕ) (v : Fin d → ℝ) : Option (Fin d) → ℝ :=
  fun a => a.elim (-∑ i, v i) v

theorem dpPartitionFullMassCoordinate_none (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionFullMassCoordinate d v none = -∑ i, v i := rfl

theorem dpPartitionFullMassCoordinate_some (d : ℕ) (v : Fin d → ℝ) (i : Fin d) :
    dpPartitionFullMassCoordinate d v (some i) = v i := rfl

theorem dpPartitionFullMassCoordinate_add (d : ℕ) (v w : Fin d → ℝ) :
    dpPartitionFullMassCoordinate d (v + w) =
      fun a => dpPartitionFullMassCoordinate d v a + dpPartitionFullMassCoordinate d w a := by
  funext a
  cases a with
  | none => simp [dpPartitionFullMassCoordinate, Finset.sum_add_distrib, add_comm]
  | some i => simp [dpPartitionFullMassCoordinate]

theorem dpPartitionFullMassCoordinate_smul (d : ℕ) (c : ℝ) (v : Fin d → ℝ) :
    dpPartitionFullMassCoordinate d (c • v) = c • dpPartitionFullMassCoordinate d v := by
  funext a
  cases a with
  | none => simp [dpPartitionFullMassCoordinate, Finset.mul_sum]
  | some i => simp [dpPartitionFullMassCoordinate]

theorem dpPartitionFullMassCoordinate_sub (d : ℕ) (v w : Fin d → ℝ) :
    dpPartitionFullMassCoordinate d (v - w) =
      fun a => dpPartitionFullMassCoordinate d v a - dpPartitionFullMassCoordinate d w a := by
  have hneg : dpPartitionFullMassCoordinate d (-w) = -dpPartitionFullMassCoordinate d w := by
    simpa using dpPartitionFullMassCoordinate_smul d (-1) w
  rw [sub_eq_add_neg, dpPartitionFullMassCoordinate_add, hneg]
  funext a
  simp [Pi.neg_apply, sub_eq_add_neg]

theorem dpPartitionFullMassCoordinate_sum_zero (d : ℕ) (v : Fin d → ℝ) :
    (∑ a, dpPartitionFullMassCoordinate d v a) = 0 := by
  rw [Fintype.sum_option]
  simp [dpPartitionFullMassCoordinate]

theorem dpPartitionFullMassCoordinate_injective (d : ℕ) :
    Function.Injective (dpPartitionFullMassCoordinate d) := by
  intro v w h
  funext i
  simpa only [dpPartitionFullMassCoordinate_some] using congrFun h (some i)

/-- `ω` is also injective: the free coordinates are the non-baseline coordinates. -/
theorem dpPartitionFullMassCoordinate_eq_zero_iff (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionFullMassCoordinate d v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    simpa only [dpPartitionFullMassCoordinate_some, Pi.zero_apply] using congrFun h (some i)
  · intro h
    rw [h]
    funext a
    cases a with
    | none => simp [dpPartitionFullMassCoordinate]
    | some i => simp [dpPartitionFullMassCoordinate]

theorem dpPartitionCellHalfNorm_eq_zero_iff {d : ℕ} (g : Option (Fin d) → ℝ) :
    dpPartitionCellHalfNorm g = 0 ↔ g = 0 := by
  constructor
  · intro h
    have hsum : (∑ a, |g a|) = 0 := by
      rw [dpPartitionCellHalfNorm] at h
      linarith
    funext a
    have hle : |g a| ≤ ∑ b, |g b| :=
      Finset.single_le_sum (s := Finset.univ) (f := fun b => |g b|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    rw [hsum] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h
    rw [h]
    simp [dpPartitionCellHalfNorm]

/-- The `1/2`-scaled coordinate map preserves the manuscript's `E_k` norm: the
library norm of `halfTangentCoordinate g` is `½‖g‖₁`. -/
theorem dpZeroSumCellsToTangent_norm (d : ℕ) (g : dpZeroSumCells d) :
    ‖dpZeroSumCellsToTangent d g‖ = dpPartitionCellHalfNorm g.1 := by
  rw [show dpZeroSumCellsToTangent d g = halfTangentCoordinate g.1
      (dpPartitionIntegrableCount g.1)
      (by rw [integral_count]; exact dpZeroSumCells_mem.mp g.2) from rfl,
    dpPartitionHalfTangentCoordinate_norm_count]

theorem dpZeroSumCellsToTangent_injective (d : ℕ) :
    Function.Injective (dpZeroSumCellsToTangent d) := by
  intro g k h
  have hsub : dpZeroSumCellsToTangent d (g - k) = 0 := by rw [map_sub, h, sub_self]
  have hnorm : dpPartitionCellHalfNorm (g - k).1 = 0 := by
    rw [← dpZeroSumCellsToTangent_norm d (g - k), hsub, norm_zero]
  exact sub_eq_zero.mp (Subtype.ext ((dpPartitionCellHalfNorm_eq_zero_iff _).mp hnorm))

/-- **The manuscript's `E_k` norm on the free coordinates**, i.e. `½‖ω v‖₁`
(read through the full-mass-coordinate equivalence of `T`).  This is the norm for
which `T` is an isometry; it is *not* the Euclidean norm of `E d`. -/
def dpPartitionFreeHalfNorm (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  dpPartitionCellHalfNorm (dpPartitionFullMassCoordinate d v)

theorem dpPartitionFreeHalfNorm_eq (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionFreeHalfNorm d v = (∑ i, |v i| + |∑ i, v i|) / 2 := by
  simp [dpPartitionFreeHalfNorm, dpPartitionCellHalfNorm, Fintype.sum_option,
    dpPartitionFullMassCoordinate, add_comm]

/-- The full-mass-coordinate map `ω` as a linear map into `E_k` (`dpZeroSumCells`). -/
def dpPartitionFullMassCellsLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] dpZeroSumCells d where
  toFun v := ⟨dpPartitionFullMassCoordinate d v, by
    rw [dpZeroSumCells_mem]
    exact dpPartitionFullMassCoordinate_sum_zero d v⟩
  map_add' v w := Subtype.ext (dpPartitionFullMassCoordinate_add d v w)
  map_smul' c v := Subtype.ext (dpPartitionFullMassCoordinate_smul d c v)

theorem dpPartitionFullMassCellsLinearMap_apply (d : ℕ) (v : Fin d → ℝ) :
    (dpPartitionFullMassCellsLinearMap d v).1 = dpPartitionFullMassCoordinate d v := rfl

/-- Forgetting the baseline coordinate: the free coordinates of a zero-sum cell
vector.  Together with `dpPartitionFullMassCellsLinearMap` this is the
full-mass ↔ free-coordinate equivalence. -/
def dpPartitionFreeCellsLinearMap (d : ℕ) : dpZeroSumCells d →ₗ[ℝ] (Fin d → ℝ) where
  toFun g := fun i => g.1 (some i)
  map_add' g k := by funext i; rfl
  map_smul' c g := by funext i; rfl

theorem dpPartitionFreeCellsLinearMap_apply (d : ℕ) (g : dpZeroSumCells d) (i : Fin d) :
    dpPartitionFreeCellsLinearMap d g i = g.1 (some i) := rfl

/-- `ω` followed by forgetting the baseline is the identity. -/
theorem dpPartitionFullMassCellsLinearMap_right_inv (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionFreeCellsLinearMap d (dpPartitionFullMassCellsLinearMap d v) = v := by
  funext i
  simp only [dpPartitionFreeCellsLinearMap_apply, dpPartitionFullMassCellsLinearMap_apply,
    dpPartitionFullMassCoordinate_some]

/-- A zero-sum cell vector is recovered from its free coordinates: the baseline
component is forced by `1ᵀx = 0`. -/
theorem dpPartitionFullMassCellsLinearMap_left_inv (d : ℕ) (g : dpZeroSumCells d) :
    dpPartitionFullMassCellsLinearMap d (dpPartitionFreeCellsLinearMap d g) = g := by
  refine Subtype.ext ?_
  funext a
  cases a with
  | none =>
    simp only [dpPartitionFullMassCellsLinearMap_apply, dpPartitionFreeCellsLinearMap_apply,
      dpPartitionFullMassCoordinate_none]
    have h := dpZeroSumCells_mem.mp g.2
    rw [Fintype.sum_option] at h
    linarith
  | some i =>
    simp only [dpPartitionFullMassCellsLinearMap_apply, dpPartitionFreeCellsLinearMap_apply,
      dpPartitionFullMassCoordinate_some]

theorem dpPartitionFullMassCellsLinearMap_injective (d : ℕ) :
    Function.Injective (dpPartitionFullMassCellsLinearMap d) := fun v w h => by
  have := congrArg (dpPartitionFreeCellsLinearMap d) h
  simpa only [dpPartitionFullMassCellsLinearMap_right_inv] using this

theorem dpPartitionFullMassCellsLinearMap_surjective (d : ℕ) :
    Function.Surjective (dpPartitionFullMassCellsLinearMap d) := fun g =>
  ⟨dpPartitionFreeCellsLinearMap d g, dpPartitionFullMassCellsLinearMap_left_inv d g⟩

/-- **The full-mass ↔ free-coordinate equivalence**: `E_k = {x : 1ᵀx = 0}` is
linearly isomorphic to the free coordinates `Fin d → ℝ` by `v ↦ ω v` (the baseline
coordinate being determined by `1ᵀx = 0`). -/
noncomputable def dpPartitionFullMassCellsEquiv (d : ℕ) :
    (Fin d → ℝ) ≃ₗ[ℝ] dpZeroSumCells d :=
  LinearEquiv.ofBijective (dpPartitionFullMassCellsLinearMap d)
    ⟨dpPartitionFullMassCellsLinearMap_injective d,
      dpPartitionFullMassCellsLinearMap_surjective d⟩

theorem dpPartitionFullMassCellsEquiv_apply (d : ℕ) (v : Fin d → ℝ) :
    (dpPartitionFullMassCellsEquiv d v).1 = dpPartitionFullMassCoordinate d v := rfl

/-- The full-mass embedding of the free coordinates into the profile space
(`1/2`-scaled coordinate of `ω v`); `T` is this map on `E d`. -/
def dpPartitionFullMassEmbedding (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] dpPartitionProfileSpace d :=
  (dpZeroSumCellsToTangent d).comp (dpPartitionFullMassCellsLinearMap d)

theorem dpPartitionFullMassEmbedding_apply (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionFullMassEmbedding d v =
      halfTangentCoordinate (dpPartitionFullMassCoordinate d v) (dpPartitionIntegrableCount _)
        (by rw [integral_count]; exact dpPartitionFullMassCoordinate_sum_zero d v) := rfl

/-- **Isometry of the full-mass embedding** with respect to the manuscript's `E_k`
norm `dpPartitionFreeHalfNorm`. -/
theorem dpPartitionFullMassEmbedding_isometry (d : ℕ) (v : Fin d → ℝ) :
    ‖dpPartitionFullMassEmbedding d v‖ = dpPartitionFreeHalfNorm d v := by
  rw [dpPartitionFullMassEmbedding_apply, dpPartitionHalfTangentCoordinate_norm_count]
  rfl

theorem dpPartitionFullMassEmbedding_injective (d : ℕ) :
    Function.Injective (dpPartitionFullMassEmbedding d) :=
  (dpZeroSumCellsToTangent_injective d).comp (dpPartitionFullMassCellsLinearMap_injective d)

/-- The **raw** (un-halved) full-mass embedding `v ↦ [ω v]`, i.e. the un-scaled
`L¹` class of the full-mass coordinate vector.  This is the object that `2 • T`
must be; the identity is `dpPartitionFullMassEmbedding_two_smul`. -/
def dpPartitionRawFullMassEmbedding (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] dpPartitionProfileSpace d where
  toFun v := dpPartitionRawCoordinate (dpPartitionFullMassCoordinate d v)
    (dpPartitionIntegrableCount _)
    (by rw [integral_count]; exact dpPartitionFullMassCoordinate_sum_zero d v)
  map_add' v w := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, dpPartitionRawCoordinate_coe]
    rw [dpPartitionFullMassCoordinate_add]
    exact Integrable.toL1_add _ _ _ _
  map_smul' c v := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, dpPartitionRawCoordinate_coe]
    rw [dpPartitionFullMassCoordinate_smul]
    exact Integrable.toL1_smul (𝕜 := ℝ)
      (dpPartitionFullMassCoordinate d v) (dpPartitionIntegrableCount _) c

theorem dpPartitionRawFullMassEmbedding_apply (d : ℕ) (v : Fin d → ℝ) :
    dpPartitionRawFullMassEmbedding d v =
      dpPartitionRawCoordinate (dpPartitionFullMassCoordinate d v)
        (dpPartitionIntegrableCount _)
        (by rw [integral_count]; exact dpPartitionFullMassCoordinate_sum_zero d v) := rfl

/-- **The scaling identity, at the level of the free coordinates**: `2 • T` is the
raw (un-halved) full-mass embedding, i.e. `(2 • T) v = [ω v]`.  Equivalently, `T`
is the `1/2`-scaled embedding. -/
theorem dpPartitionFullMassEmbedding_two_smul (d : ℕ) :
    (2 : ℝ) • dpPartitionFullMassEmbedding d = dpPartitionRawFullMassEmbedding d := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, dpPartitionFullMassEmbedding_apply,
    dpPartitionRawFullMassEmbedding_apply, dpPartitionRawCoordinate_eq_two_smul]

def dpPartitionGaussianEmbeddingCore (d : ℕ) : E d →ₗ[ℝ] dpPartitionProfileSpace d where
  toFun v := dpPartitionFullMassEmbedding d (fun i => v i)
  map_add' v w := map_add (dpPartitionFullMassEmbedding d) (fun i => v i) (fun i => w i)
  map_smul' c v := map_smul (dpPartitionFullMassEmbedding d) c (fun i => v i)

/-- **`T`, the canonical coordinate map of `G_𝒫`.** The free
coordinates of the Gaussian parameter are placed in the non-baseline cells, the
baseline is fixed by `1ᵀx = 0`, and the `1/2`-scaled `L¹` coordinate is taken.
See the section docstring for the isometry and scaling properties proved below. -/
noncomputable def dpPartitionGaussianEmbedding (d : ℕ) :
    E d →L[ℝ] dpPartitionProfileSpace d :=
  (dpPartitionGaussianEmbeddingCore d).toContinuousLinearMap

def dpPartitionRawGaussianEmbeddingCore (d : ℕ) : E d →ₗ[ℝ] dpPartitionProfileSpace d where
  toFun v := dpPartitionRawFullMassEmbedding d (fun i => v i)
  map_add' v w := map_add (dpPartitionRawFullMassEmbedding d) (fun i => v i) (fun i => w i)
  map_smul' c v := map_smul (dpPartitionRawFullMassEmbedding d) c (fun i => v i)

/-- The un-halved mirror of `T`: the raw `L¹` coordinate of the full-mass vector.
Equal to `2 • T` by `dpPartitionGaussianEmbedding_two_smul_eq_raw`; recorded (as in
the factor audit) so that the wrong, `2`-scaled coordinate is never silently used. -/
noncomputable def dpPartitionRawGaussianEmbedding (d : ℕ) :
    E d →L[ℝ] dpPartitionProfileSpace d :=
  (dpPartitionRawGaussianEmbeddingCore d).toContinuousLinearMap

theorem dpPartitionGaussianEmbedding_apply (d : ℕ) (v : E d) :
    dpPartitionGaussianEmbedding d v = dpPartitionFullMassEmbedding d (fun i => v i) := rfl

theorem dpPartitionRawGaussianEmbedding_apply (d : ℕ) (v : E d) :
    dpPartitionRawGaussianEmbedding d v = dpPartitionRawFullMassEmbedding d (fun i => v i) := rfl

/-- **The scaling obligation of `T`, verified**: `2 • T` is the raw full-mass
embedding.  This is the acceptance condition named by
`dpPartitionStateLaw_map_two_smul`. -/
theorem dpPartitionGaussianEmbedding_two_smul_eq_raw (d : ℕ) :
    (2 : ℝ) • dpPartitionGaussianEmbedding d = dpPartitionRawGaussianEmbedding d := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply, dpPartitionGaussianEmbedding_apply,
    dpPartitionRawGaussianEmbedding_apply, ← LinearMap.smul_apply,
    dpPartitionFullMassEmbedding_two_smul]

theorem dpPartitionRawGaussianEmbedding_eq_two_smul (d : ℕ) :
    dpPartitionRawGaussianEmbedding d = (2 : ℝ) • dpPartitionGaussianEmbedding d :=
  (dpPartitionGaussianEmbedding_two_smul_eq_raw d).symm

/-- **`T` is an isometry** for the transported `E_k` norm
`dpPartitionFreeHalfNorm d v = ½‖ω v‖₁`, i.e. the image carries the manuscript's
`E_k` norm.  (Not the Euclidean norm of `E d`.) -/
theorem dpPartitionGaussianEmbedding_isometry (d : ℕ) (v : E d) :
    ‖dpPartitionGaussianEmbedding d v‖ = dpPartitionFreeHalfNorm d (fun i => v i) := by
  rw [dpPartitionGaussianEmbedding_apply, dpPartitionFullMassEmbedding_isometry]

/-- **The `E_k` distance identity for `T`**: the metric on the image of `T` is the
manuscript's `½‖·‖₁` metric on the full-mass coordinates. -/
theorem dpPartitionGaussianEmbedding_dist_eq (d : ℕ) (v w : E d) :
    dist (dpPartitionGaussianEmbedding d v) (dpPartitionGaussianEmbedding d w) =
      dpPartitionFreeHalfNorm d (fun i => v i - w i) := by
  rw [dist_eq_norm, ← map_sub, dpPartitionGaussianEmbedding_isometry,
    show (fun i => (v - w) i) = (fun i => v i - w i) from rfl]

theorem dpPartitionGaussianEmbedding_eq_zero_iff (d : ℕ) (v : E d) :
    dpPartitionGaussianEmbedding d v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hnorm : dpPartitionFreeHalfNorm d (fun i => v i) = 0 := by
      rw [← dpPartitionGaussianEmbedding_isometry, hv, norm_zero]
    have hsum : (∑ i, |v i| + |∑ i, v i|) = 0 := by
      rw [dpPartitionFreeHalfNorm_eq] at hnorm
      linarith
    have hcoord : ∀ i, v i = 0 := by
      intro i
      have hle : |v i| ≤ ∑ i, |v i| + |∑ i, v i| := by
        have h1 : |v i| ≤ ∑ j, |v j| :=
          Finset.single_le_sum (s := Finset.univ) (f := fun j => |v j|)
            (fun b _ => abs_nonneg _) (Finset.mem_univ i)
        linarith [abs_nonneg (∑ j, v j)]
      rw [hsum] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have heq : WithLp.ofLp v = 0 := funext hcoord
    simpa only [WithLp.ofLp_eq_zero] using heq
  · intro hv
    rw [hv, map_zero]

/-- `T` is injective (embedding property). -/
theorem dpPartitionGaussianEmbedding_injective (d : ℕ) :
    Function.Injective (dpPartitionGaussianEmbedding d) := by
  intro v w hvw
  have hsub : dpPartitionGaussianEmbedding d (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp ((dpPartitionGaussianEmbedding_eq_zero_iff d (v - w)).mp hsub)

/-- **The instantiated scaling obligation of `G_𝒫`.**  Doubling the coordinates of
`dpPartitionStateLaw dpPartitionGaussianEmbedding q` gives the raw
(manuscript-coordinate) law whose coefficient map is the raw full-mass embedding
`2 • T`.  This is `dpPartitionStateLaw_map_two_smul` with the constructed `T`. -/
theorem dpPartitionStateLaw_gaussianEmbedding_map_two_smul (d : ℕ)
    (q : CategoricalParameter d) :
    (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q).map
        (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (dpPartitionProfileSpace d))) =
      (((translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0 :
        ProbabilityMeasure (E d)) : Measure (E d))).map
        (dpPartitionRawGaussianEmbedding d) := by
  rw [dpPartitionStateLaw_map_two_smul, dpPartitionGaussianEmbedding_two_smul_eq_raw]

/-- The matrix of the full-mass coordinate map `T`: column `i` is `ω(eᵢ)`, i.e. the
free coordinate `i` is placed in cell `some i` and the baseline row is `-1`. -/
def dpPartitionFullMassMatrix (d : ℕ) : Matrix (Option (Fin d)) (Fin d) ℝ :=
  fun a i => dpPartitionFullMassCoordinate d (Pi.single i 1) a

theorem dpPartitionFullMassMatrix_none (d : ℕ) (i : Fin d) :
    dpPartitionFullMassMatrix d none i = -1 := by
  simp [dpPartitionFullMassMatrix, dpPartitionFullMassCoordinate]

/-- The non-baseline block of the full-mass matrix is the identity: `T` carries the
free coordinates as the non-baseline cell coordinates.  This is the sheet on which
`dpPartitionCellCovariance_nonbaseline_block` identifies the manuscript's `Σ_π`
with the library's `categoricalCovariance`. -/
theorem dpPartitionFullMassMatrix_some (d : ℕ) (j i : Fin d) :
    dpPartitionFullMassMatrix d (some j) i = if j = i then 1 else 0 := by
  simp [dpPartitionFullMassMatrix, dpPartitionFullMassCoordinate, Pi.single_apply]

/-- Restoring the baseline coordinate transports the free categorical
covariance to the full `diag(π) - ππᵀ` covariance, including the baseline row
and column. Only the total-mass identity is needed. -/
theorem dpPartitionFullMassMatrix_covariance {d : ℕ} (π : Option (Fin d) → ℝ)
    (hπ : ∑ a, π a = 1) :
    dpPartitionFullMassMatrix d * categoricalCovariance (fun i => π (some i)) *
        (dpPartitionFullMassMatrix d).transpose = dpPartitionCellCovariance π := by
  have he : dpPartitionFullMassMatrix d = categoricalBaselineMatrix d := by
    ext a i
    cases a <;> simp [dpPartitionFullMassMatrix_none, dpPartitionFullMassMatrix_some]
  simpa only [he, dpPartitionCellCovariance] using categoricalBaselineMatrix_covariance π hπ

/-! ## §10 Discarding unused labels

After merging `P₀`-null cells the retained cells are positive
(`mergeNullCells_positive_range`), but the *unused* labels of `Option (Fin d)` have
empty fibres, so the hypothesis `∀ a, P₀ (f ⁻¹' {a}) ≠ 0` of
`dpPartition_exists_categoricalParameter` fails.  This section removes that
hypothesis: `dpPartitionLabelEquiv` relabels the labels actually used by `f` — the
finite set `Set.range f`, on which positivity is all that is assumed — by
`Option (Fin d')` with `d' = |Set.range f| − 1` (the effective alphabet size minus
one).  Pulling `f` back along the inverse relabeling gives a partition `g` with
positive mass on **every** label, so `exists_option_categoricalParameter_map_eq`
produces `q : CategoricalParameter d'` with `P₀.map g = categoricalLaw q`, and hence

`P₀.map f = (categoricalLaw q).map (Subtype.val ∘ e)`

with `e : Option (Fin d') ≃ Set.range f` the relabeling.  The unused labels are
thus discarded rather than assumed away; the original
`dpPartition_exists_categoricalParameter` remains available when positivity of all
`Option (Fin d)` fibres is known. -/

/-- Relabeling of the used labels of a partition by `Option (Fin (|C| − 1))`, where
`C` is the (finite) set of used labels.  This is the `C`-type → `Fin k` relabeling
needed to discard unused labels. -/
noncomputable def dpPartitionLabelEquiv {d : ℕ} (C : Set (Option (Fin d))) [Fintype C]
    [Nonempty C] : Option (Fin (Fintype.card C - 1)) ≃ C :=
  (finSuccEquiv (Fintype.card C - 1)).symm.trans
    ((Fin.castOrderIso (Nat.succ_pred_eq_of_pos Fintype.card_pos)).toEquiv.trans
      (Fintype.equivFin C).symm)

/-- **Discarding unused labels.**  If a finite measurable partition has positive
`P₀`-mass on every label it actually uses (positivity on `Set.range f`, exactly what
`mergeNullCells_positive_range` supplies for the merged representative), then, after
relabeling its used labels by `Option (Fin d')` with `d' = |Set.range f| − 1`, it is
the push-forward of a `CategoricalParameter d'` law.  This removes the hypothesis
`∀ a, P₀ (f ⁻¹' {a}) ≠ 0` of `dpPartition_exists_categoricalParameter`, at the cost
of passing to the effective alphabet. -/
theorem dpPartition_exists_categoricalParameter_range (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, P₀ (f ⁻¹' {a}) ≠ 0) :
    ∃ (d' : ℕ) (e : Option (Fin d') ≃ Set.range f) (q : CategoricalParameter d'),
      P₀.map f = (categoricalLaw q).map (Subtype.val ∘ ⇑e) := by
  classical
  let C : Set (Option (Fin d)) := Set.range f
  haveI : Fintype C := (Set.finite_univ.subset (Set.subset_univ C)).fintype
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P₀
  haveI : Nonempty C := ⟨⟨f x₀, Set.mem_range_self x₀⟩⟩
  refine ⟨Fintype.card C - 1, dpPartitionLabelEquiv C, ?_⟩
  let e₀ := dpPartitionLabelEquiv C
  let φ : Option (Fin d) → Option (Fin (Fintype.card C - 1)) :=
    fun a => if h : a ∈ C then e₀.symm ⟨a, h⟩ else none
  let g : X → Option (Fin (Fintype.card C - 1)) := φ ∘ f
  have hg : Measurable g := (measurable_of_countable φ).comp hf
  have hgx : ∀ x, g x = e₀.symm ⟨f x, Set.mem_range_self x⟩ := fun x =>
    dite_eq_left (Set.mem_range_self x)
  have hφeq : ∀ x, f x = (e₀ (g x)).val := by
    intro x
    rw [hgx x]
    simp
  have hfiber : ∀ a : Option (Fin (Fintype.card C - 1)),
      g ⁻¹' {a} = f ⁻¹' {(e₀ a).val} := by
    intro a
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h1 : e₀ (g x) = e₀ a := by rw [hx]
      rw [hgx x] at h1
      simp only [Equiv.apply_symm_apply] at h1
      simpa using congrArg Subtype.val h1
    · intro hx
      rw [hgx x]
      have h2 : (⟨f x, Set.mem_range_self x⟩ : C) = e₀ a := Subtype.ext hx
      rw [h2, Equiv.symm_apply_apply]
  have hposg : ∀ a, P₀ (g ⁻¹' {a}) ≠ 0 := by
    intro a
    rw [hfiber a]
    exact hpos (e₀ a).val (e₀ a).2
  obtain ⟨q, hq⟩ := exists_option_categoricalParameter_map_eq (P := P₀) g hg hposg
  refine ⟨q, ?_⟩
  calc P₀.map f = P₀.map ((Subtype.val ∘ ⇑e₀) ∘ g) := by
        refine Measure.map_congr (Filter.Eventually.of_forall fun x => ?_)
        show f x = (e₀ (g x)).val
        exact hφeq x
    _ = (P₀.map g).map (Subtype.val ∘ ⇑e₀) :=
        (Measure.map_map (measurable_of_countable _) hg).symm
    _ = (categoricalLaw q).map (Subtype.val ∘ ⇑e₀) := by rw [hq]

/-- Discarding unused labels for the merged representative
(`mergeNullCells_positive_range`): no positivity hypothesis on the empty fibres is
needed. -/
theorem dpPartition_mergeNullCells_exists_categoricalParameter (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (c₀ : Option (Fin d)) (hc₀ : P₀ (f ⁻¹' {c₀}) ≠ 0) :
    ∃ (d' : ℕ) (e : Option (Fin d') ≃ Set.range (mergeNullCells (P := P₀) f c₀))
      (q : CategoricalParameter d'),
      P₀.map (mergeNullCells (P := P₀) f c₀) = (categoricalLaw q).map (Subtype.val ∘ ⇑e) :=
  dpPartition_exists_categoricalParameter_range P₀ _
    (mergeNullCells_measurable (P := P₀) f c₀ hf)
    (mergeNullCells_positive_range (P := P₀) f c₀ hc₀)

/-- The same, stated for the merged representative `dpPartitionMergeNullCells` of a
`DPFinitePartition`. -/
theorem dpPartitionMergeNullCells_exists_categoricalParameter (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (par : DPFinitePartition X) (c₀ : Option (Fin par.d))
    (hc₀ : P₀ (par.f ⁻¹' {c₀}) ≠ 0) :
    ∃ (d' : ℕ) (e : Option (Fin d') ≃ Set.range (dpPartitionMergeNullCells P₀ par c₀).f)
      (q : CategoricalParameter d'),
      P₀.map (dpPartitionMergeNullCells P₀ par c₀).f =
        (categoricalLaw q).map (Subtype.val ∘ ⇑e) :=
  dpPartition_mergeNullCells_exists_categoricalParameter P₀ par.f par.measurable_f c₀ hc₀

end FormalDP
