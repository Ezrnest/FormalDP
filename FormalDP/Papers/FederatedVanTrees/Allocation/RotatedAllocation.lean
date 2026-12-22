import FormalDP.LinearAlgebra.OrthogonalConjugation
import FormalDP.Papers.FederatedVanTrees.Allocation.ConstantDesign
import FormalDP.Papers.FederatedVanTrees.Allocation.ExactDual

/-!
# Orthogonal invariance of the allocation problem in Section III

The same change of coordinates acts on the prior and on every raw
information matrix. Ranks and eigenspaces may vary with the parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {Θ ι : Type*} [MeasurableSpace Θ] {p q : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ
namespace AllocationData
variable (D : AllocationData Θ ι p)

/-- Express information in the coordinates given by the columns of U. -/
def rotated (U : Mat) : AllocationData Θ ι p where
  prior := D.prior
  probability := D.probability
  J₀ := Uᴴ * D.J₀ * U
  J := fun θ i => Uᴴ * D.J θ i * U
  psd := fun θ i => (D.psd θ i).conjTranspose_mul_mul_same U
  measurable := fun i =>
    (stronglyMeasurable_const.mul (D.measurable i)).mul stronglyMeasurable_const
  integrable := fun i => ((informationCoordinates U).integrable_comp
    ((integrable_norm_iff (D.measurable i).aestronglyMeasurable).mp (D.integrable i))).norm
  n := D.n
  ρ := D.ρ
  nonneg := D.nonneg

variable [Fintype ι]

/-- The upper constraint by the range projection may be relaxed to the
identity, even for a parameter-dependent measurable design. -/
theorem total_mem_of_full {B : Alloc}
    (hb : ∀ i, StronglyMeasurable (fun θ => B θ i) ∧
      ∀ θ, B θ i ∈ spectralAllocations 1 (D.budget i)) :
    D.total B ∈ D.total '' D.feasible := by
  let P (θ : Θ) (i : ι) := informationProjection (D.psd θ i)
  refine ⟨fun θ i => P θ i * B θ i * P θ i, fun i => ?_, ?_⟩
  · have hp : StronglyMeasurable (fun θ => P θ i) := (D.measurable i).mul
      (rangeInverse_stronglyMeasurable (fun θ => D.psd θ i) (D.measurable i))
    exact ⟨(hp.mul (hb i).1).mul hp, fun θ =>
      spectralAllocations_compress (informationProjection_hermitian _)
        (informationProjection_idempotent _) ((hb i).2 θ)⟩
  · simp only [total, allocationInformation, allocatedFisher, P, informationSqrt_compress]

variable {U : Matrix (Fin p) (Fin p) ℝ} (hu : Uᴴ * U = 1)
include hu

omit [Fintype ι] in
theorem rotated_back : (D.rotated U).rotated Uᴴ = D := by
  simp only [rotated, Matrix.conjTranspose_conjTranspose, informationCoordinates_cancel hu]

theorem rotated_mem {B : Alloc} (hb : B ∈ D.feasible) :
    Uᴴ * D.total B * U ∈ (D.rotated U).total '' (D.rotated U).feasible := by
  let A (θ : Θ) (i : ι) := Uᴴ * B θ i * U
  have ha (i : ι) : StronglyMeasurable (fun θ => A θ i) ∧
      ∀ θ, A θ i ∈ spectralAllocations 1 ((D.rotated U).budget i) := by
    refine ⟨(stronglyMeasurable_const.mul (hb i).1).mul stronglyMeasurable_const,fun θ => ?_⟩
    have h := spectralAllocations_coordinates hu (spectralAllocations_le_one
      (informationProjection_hermitian _) (informationProjection_idempotent _)
      (t := D.budget i) ((hb i).2 θ))
    rw [mul_one, hu] at h
    exact h
  have he (θ : Θ) :
      allocatedFisher (D.rotated U).J A θ = informationCoordinates U (allocatedFisher D.J B θ) := by
    change (∑ i, CFC.sqrt (Uᴴ * D.J θ i * U) * (Uᴴ * B θ i * U) *
      CFC.sqrt (Uᴴ * D.J θ i * U)) = Uᴴ * allocatedFisher D.J B θ * U
    simp only [allocatedFisher, informationSqrt_coordinates hu (D.psd θ _),
      informationCoordinates_mul hu, Matrix.mul_sum, Matrix.sum_mul]
  have hi : Integrable (allocatedFisher (D.rotated U).J A) D.prior := by
    rw [funext he]
    exact (informationCoordinates U).integrable_comp (D.integrable_field hb)
  have heq : (D.rotated U).total A = Uᴴ * D.total B * U := by
    rw [D.total_eq hb, Matrix.mul_add, Matrix.add_mul]
    change Uᴴ * D.J₀ * U + _ = _
    congr 1
    have hc := (informationCoordinates U).integral_comp_comm (D.integrable_field hb)
    rw [← show (∫ θ, allocatedFisher (D.rotated U).J A θ ∂D.prior) =
        Uᴴ * (∫ θ, allocatedFisher D.J B θ ∂D.prior) * U from by rw [funext he]; exact hc]
    ext i j
    exact ((congrArg (fun f => f j) (eval_integral (fun i => hi.eval i) i)).trans
      (eval_integral (fun j => (hi.eval i).eval j) j)).symm
  exact heq ▸ (D.rotated U).total_mem_of_full ha

/-- Exact conjugacy of the full sets of attainable total matrices. -/
theorem rotated_totals :
    (D.rotated U).total '' (D.rotated U).feasible =
      (fun A => Uᴴ * A * U) '' (D.total '' D.feasible) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨B,hb,rfl⟩
    have hu' : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hu]
    have h := (D.rotated U).rotated_mem hu' hb
    rw [D.rotated_back hu, Matrix.conjTranspose_conjTranspose] at h
    exact ⟨_,h,by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul,
      Matrix.mul_one]⟩
  · rintro _ ⟨_,⟨B,hb,rfl⟩,rfl⟩
    exact D.rotated_mem hu hb

theorem rotated_objective (g : Mat → ℝ≥0∞) :
    (⨅ B, ⨅ _ : B ∈ (D.rotated U).feasible, g ((D.rotated U).total B)) =
      ⨅ B, ⨅ _ : B ∈ D.feasible, g (Uᴴ * D.total B * U) := by
  rw [← iInf_image (f := (D.rotated U).total) (g := g), D.rotated_totals hu,
    iInf_image, iInf_image]

/-- The identity-target value of III.4 is unchanged in the new basis. -/
theorem rotated_value :
    let S := D.rotated U
    federatedMatrixValue S.prior S.J₀ S.J S.psd S.n S.ρ =
      federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ := by
  have he (A : Mat) : extendedInverseLoss 1 (Uᴴ * A * U) = extendedInverseLoss 1 A := by
    simpa only [mul_one, hu] using extendedInverseLoss_coordinates hu 1 A
  have h := D.rotated_objective hu (extendedInverseLoss 1)
  simp only [he] at h
  exact h

/-- The target changes to L U when the parameter basis changes to U. -/
theorem rotated_loss (L : Matrix (Fin q) (Fin p) ℝ) :
    (⨅ B, ⨅ _ : B ∈ (D.rotated U).feasible,
      ENNReal.ofReal ((D.rotated U).loss (L * U) B)) =
      ⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B) := by
  have h := D.rotated_objective hu
    (fun A => ENNReal.ofReal (Matrix.trace (L * U * A⁻¹ * (L * U)ᵀ)))
  simp only [inverseContrast_coordinates hu] at h
  exact h

end AllocationData
end FormalDP
end
