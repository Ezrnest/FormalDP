import FormalDP.Papers.FederatedVanTrees.Allocation.AllocationGeometry

/-!
# Constant design matrices

When the raw information is constant almost everywhere, averaging the
allocation and compressing to the design range preserves the entire
attainable information set. A zero multiplier need not preserve rank.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

theorem informationSqrt_smul {J : Mat} (hJ : J.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • J) = Real.sqrt c • CFC.sqrt J := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
      CFC.sqrt_mul_sqrt_self _ hJ.nonneg]
  · exact smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _)

theorem informationSqrt_scale {J : Mat} (hJ : J.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (B : Mat) :
    CFC.sqrt (c • J) * B * CFC.sqrt (c • J) =
      c • (CFC.sqrt J * B * CFC.sqrt J) := by
  rw [informationSqrt_smul hJ hc, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hc]

theorem informationSqrt_compress {J : Mat} (hJ : J.PosSemidef) (B : Mat) :
    CFC.sqrt J * (informationProjection hJ * B * informationProjection hJ) * CFC.sqrt J =
      CFC.sqrt J * B * CFC.sqrt J := by
  have he := informationSqrt_mul_projection hJ
  have he' := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul, (informationProjection_hermitian hJ).eq,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).isHermitian.eq] at he'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, he']

namespace AllocationData
variable {Θ ι : Type*} [MeasurableSpace Θ] (D : AllocationData Θ ι p)
    {B : Θ → ι → Matrix (Fin p) (Fin p) ℝ}

theorem allocation_integrable (hb : B ∈ D.feasible) (i : ι) :
    Integrable (fun θ => B θ i) D.prior := by
  letI := D.probability
  apply (integrable_const ‖(1 : Mat)‖).mono' (hb i).1.aestronglyMeasurable
  filter_upwards [] with θ
  have h := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) (t := D.budget i) (B := B θ i) ((hb i).2 θ)
  exact posSemidef_norm_le_of_difference h.1 h.2.1

theorem average_allocation (hb : B ∈ D.feasible) (i : ι) :
    (∫ θ, B θ i ∂D.prior) ∈ spectralAllocations 1 (D.budget i) := by
  letI := D.probability
  apply (spectralAllocations_convex _ _).integral_mem (spectralAllocations_isClosed _ _)
    _ (D.allocation_integrable hb i)
  filter_upwards [] with θ
  exact spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) ((hb i).2 θ)

variable (S : ι → Matrix (Fin p) (Fin p) ℝ) (hS : ∀ i, (S i).PosSemidef) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • S i)
    [Fintype ι]

include hc he in
theorem total_average (hps : ∀ i, (S i).PosSemidef) (hb : B ∈ D.feasible) :
    D.total B = D.J₀ + ∑ i, c i •
      (CFC.sqrt (S i) * (∫ θ, B θ i ∂D.prior) * CFC.sqrt (S i)) := by
  rw [D.total_eq hb]
  unfold allocatedFisher
  rw [integral_finsetSum _ (fun i _ =>
    D.contribution_integrable hb i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let f : Mat →ₗ[ℝ] Mat :=
    { toFun := fun X => CFC.sqrt (S i) * X * CFC.sqrt (S i)
      map_add' := by intros; simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hi := f.toContinuousLinearMap.integral_comp_comm (D.allocation_integrable hb i)
  change (∫ θ, CFC.sqrt (S i) * B θ i * CFC.sqrt (S i) ∂D.prior) =
    CFC.sqrt (S i) * (∫ θ, B θ i ∂D.prior) * CFC.sqrt (S i) at hi
  rw [← hi, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [he] with θ hθ
  rw [hθ, informationSqrt_scale (hps i) (hc i)]

include hc he in
/-- Exactly the same information matrices are attainable with one fixed
allocation per client on the range of its unscaled design. -/
theorem constant_design :
    D.total '' D.feasible =
      (fun A : ι → Mat => D.J₀ + ∑ i, c i • (CFC.sqrt (S i) * A i * CFC.sqrt (S i))) ''
        {A | ∀ i, A i ∈ spectralAllocations (informationProjection (hS i)) (D.budget i)} := by
  letI := D.probability
  apply Set.Subset.antisymm
  · rintro _ ⟨B,hb,rfl⟩
    refine ⟨fun i => informationProjection (hS i) * (∫ θ, B θ i ∂D.prior) *
      informationProjection (hS i), fun i => spectralAllocations_compress
        (informationProjection_hermitian _) (informationProjection_idempotent _)
        (D.average_allocation hb i), ?_⟩
    rw [D.total_average S c hc he hS hb]
    simp only [informationSqrt_compress]
  · rintro _ ⟨A,hA,rfl⟩
    let B (θ : Θ) (i : ι) := informationProjection (D.psd θ i) * A i *
      informationProjection (D.psd θ i)
    have hb : B ∈ D.feasible := by
      intro i
      have hp := (D.measurable i).mul (rangeInverse_stronglyMeasurable
        (fun θ => D.psd θ i) (D.measurable i))
      refine ⟨(hp.mul stronglyMeasurable_const).mul hp, fun θ => ?_⟩
      exact spectralAllocations_compress (informationProjection_hermitian _)
        (informationProjection_idempotent _) (spectralAllocations_le_one
          (informationProjection_hermitian _) (informationProjection_idempotent _) (hA i))
    refine ⟨B,hb,?_⟩
    rw [D.total_eq hb]
    congr 1
    rw [← show (∫ _ : Θ, ∑ i, c i • (CFC.sqrt (S i) * A i * CFC.sqrt (S i)) ∂D.prior) =
          ∑ i, c i • (CFC.sqrt (S i) * A i * CFC.sqrt (S i)) by simp]
    apply integral_congr_ae
    filter_upwards [he] with θ hθ
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [B]
    rw [informationSqrt_compress, hθ i, informationSqrt_scale (hS i) (hc i)]

include hc he in
/-- Removing the range restriction on the fixed matrices has no effect,
even if the design is singular or its multiplier vanishes. -/
theorem constant_design_full (hps : ∀ i, (S i).PosSemidef) :
    D.total '' D.feasible =
      (fun A : ι → Mat => D.J₀ + ∑ i, c i • (CFC.sqrt (S i) * A i * CFC.sqrt (S i))) ''
        {A | ∀ i, A i ∈ spectralAllocations 1 (D.budget i)} := by
  rw [D.constant_design S hps c hc he]
  apply Set.Subset.antisymm
  · rintro _ ⟨A,hA,rfl⟩
    exact ⟨A, fun i => spectralAllocations_le_one (informationProjection_hermitian (hps i))
      (informationProjection_idempotent _) (hA i), rfl⟩
  · rintro _ ⟨A,hA,rfl⟩
    exact ⟨fun i => informationProjection (hps i) * A i * informationProjection (hps i),
      fun i => spectralAllocations_compress (informationProjection_hermitian _)
        (informationProjection_idempotent _) (hA i), by simp only [informationSqrt_compress]⟩


end AllocationData
end FormalDP
end
