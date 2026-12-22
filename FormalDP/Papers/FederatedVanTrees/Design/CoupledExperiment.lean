import Mathlib.Analysis.Real.Pi.Bounds
import FormalDP.Statistics.VanTrees.LinearPrior
import FormalDP.Papers.FederatedVanTrees.Allocation.GeometryExamples
import FormalDP.Papers.FederatedVanTrees.Design.TwoDirections

/-!
# A coupled prior and a sample with information only in the first coordinate

The example after III.7 has two interpretations for a general prior.
The inverse of the prior precision in the target direction always gives a
lower bound. Equality with the target entry of the *inverse matrix* requires
the relevance test of Section III. We realize the distinction with ordinary
binary observations on a compact parallelogram.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace InformationExamples
namespace Coupled
open RankOne.TwoDirections (vector)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

def coordinates : E 2 ≃L[ℝ] E 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun θ => vector (2 * θ 0) (θ 1 - 16 * θ 0)
    invFun := fun z => vector (z 0 / 2) (z 1 + 8 * z 0)
    map_add' := by intro x y; ext i; fin_cases i <;> simp [vector] <;> ring
    map_smul' := by intro a x; ext i; fin_cases i <;> simp [vector] <;> ring
    left_inv := by intro x; ext i; fin_cases i <;> simp [vector]; ring
    right_inv := by intro x; ext i; fin_cases i <;> simp [vector] <;> ring }

abbrev region := coordinates ⁻¹' CosinePrior.cube 2 1

theorem bounds {θ : E 2} (hθ : θ ∈ region) :
    |θ 0| ≤ 1/2 ∧ |θ 1 - 16 * θ 0| ≤ 1 := by
  have ha : |2 * θ 0| ≤ 1 := hθ 0
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  exact ⟨by linarith, hθ 1⟩

def prior : CompactPrior region :=
  (CompactPrior.cosine 2 (show (0:ℝ) < 1 by norm_num)).linear coordinates

theorem coordinates_matrix :
    rectangularOperatorMatrix coordinates.toContinuousLinearMap = !![2,0; -16,1] := by
  ext i j
  rw [rectangularOperatorMatrix_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real]
  change vector _ _ i = _
  fin_cases i <;> fin_cases j <;> norm_num [vector, EuclideanSpace.basisFun_apply]

theorem prior_information :
    prior.information = Real.pi ^ 2 • !![260,-16; -16,1] := by
  rw [prior, CompactPrior.linear_information, coordinates_matrix, CompactPrior.cosine_information,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [CosinePrior.information, one_pow, div_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem prior_inverse :
    prior.information⁻¹ = (Real.pi ^ 2)⁻¹ • !![1/4,4; 4,65] := by
  apply Matrix.inv_eq_right_inv
  rw [prior_information, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem target_matrix :
    rectangularOperatorMatrix RankOne.TwoDirections.second = second := by
  ext i j
  rw [rectangularOperatorMatrix_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real]
  fin_cases i; fin_cases j <;> simp [RankOne.TwoDirections.second, second,
    EuclideanSpace.basisFun_apply]

theorem prior_only :
    (second * prior.information⁻¹ * secondᵀ).trace = 65 / Real.pi^2 := by
  rw [prior_inverse]
  norm_num [second, Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, div_eq_mul_inv]
  ring

theorem prior_only_gt : 4 < (second * prior.information⁻¹ * secondᵀ).trace := by
  rw [prior_only, lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, Real.pi_lt_four]

/-- The prior satisfies the full spectral bound used in III.7. -/
theorem prior_bound : prior.information.PosDef ∧
    ((261 * Real.pi ^ 2) • (1 : Mat) - prior.information).PosSemidef := by
  refine ⟨prior.posDef, ?_⟩
  have he : (261 * Real.pi ^ 2) • (1 : Mat) - prior.information =
      Real.pi ^ 2 • (directionMatrix (vector 1 16) + directionMatrix (vector 0 2)) := by
    rw [prior_information]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.smul_apply, Matrix.one_apply, directionMatrix_apply, vector] <;> ring
  rw [he]
  exact ((directionMatrix_posSemidef _).add (directionMatrix_posSemidef _)).smul (sq_nonneg _)

def direction := EuclideanSpace.basisFun (Fin 2) ℝ 0

theorem inner_direction (θ : E 2) : ⟪direction, θ⟫ = θ 0 := by
  rw [direction, real_inner_comm, EuclideanSpace.inner_basisFun_real]

theorem first_direction : directionMatrix direction = first := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directionMatrix_apply, first, direction, EuclideanSpace.basisFun_apply]

def sample (N : ℕ) : FederatedSample region (fun _ : Unit => Bool) (fun _ => N) :=
  fun _ _ => SignExperiment.experiment direction
    (fun θ hθ => by rw [inner_direction]; exact (bounds hθ).1)

variable (N : ℕ) (θ : E 2) (i : Unit)

theorem sample_law : (sample N).law θ i = iidLaw (SignExperiment.law (θ 0)) N := by
  rw [← inner_direction θ]
  rfl

theorem raw_information (hθ : θ ∈ region) :
    (sample N).info θ i = ((N:ℝ) * (1 - (θ 0)^2)⁻¹) • first := by
  rw [FederatedSample.info_eq_sum]
  simp only [sample, SignExperiment.fisher _ _ θ hθ, inner_direction, first_direction,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem raw_support (hN : 0 < N) (hθ : θ ∈ region) :
    0 < ((sample N).info θ i).trace ∧ (sample N).info θ i * secondᵀ = 0 := by
  rw [raw_information N θ i hθ, (first_orthogonal_second _).1]
  have := (SignExperiment.information_bounds (bounds hθ).1).1
  exact ⟨by positivity, (first_orthogonal_second _).2⟩

theorem integrable_info : Integrable (fun x => (sample N).info x i) prior.law := by
  apply (sample N).integrable_info_of_ae_bound _ i (((N:ℝ) * (4/3)) • first)
  filter_upwards [prior.concentrated] with x hx
  rw [raw_information N x i hx, ← sub_smul, ← first_direction]
  exact (directionMatrix_posSemidef _).smul (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (SignExperiment.information_bounds (bounds hx).1).2 (Nat.cast_nonneg _)))

end Coupled
end InformationExamples
end FormalDP
end
