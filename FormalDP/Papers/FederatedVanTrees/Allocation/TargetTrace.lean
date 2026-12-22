import FormalDP.Papers.FederatedVanTrees.Allocation.ExactDual

/-!
# Directional trace bounds for target risk

Testing the rectangular variational inequality along a fixed ray avoids
diagonalizing the prior or discarding information about the target.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

variable {q : ℕ}
local notation "Trial" => Matrix (Fin p) (Fin q) ℝ
local notation "Target" => Matrix (Fin q) (Fin p) ℝ

/-- A one-parameter family of trials gives a trace ratio lower bound. -/
theorem inverseTrace_ray {M : Mat} (hM : M.PosDef) (L : Target) (X : Trial)
    {c : ℝ} (hc : 0 < c) (hu : traceQuadratic M X ≤ c) :
    Matrix.trace (L * X) ^ 2 / c ≤ Matrix.trace (L * M⁻¹ * Lᵀ) := by
  let a := Matrix.trace (L * X) / c
  apply le_trans _ (traceReward_le L hM (a • X))
  have he : traceQuadratic M (a • X) = a ^ 2 * traceQuadratic M X := by
    simp [traceQuadratic, Matrix.transpose_smul, Matrix.trace_smul, pow_two, mul_assoc]
  rw [traceReward, he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  calc
    _ = 2 * (a * Matrix.trace (L * X)) - a ^ 2 * c := by unfold a; field_simp; ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) _

namespace AllocationData
variable (D : AllocationData Θ ι p)

theorem testMatrix_trace (X : Trial) (θ : Θ) (i : ι) :
    Matrix.trace (D.testMatrix X θ i) = traceQuadratic (D.J θ i) X := by
  rw [testMatrix, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg,
    traceQuadratic, Matrix.trace_mul_cycle Xᵀ, Matrix.trace_mul_comm]

/-- Separate the raw information along X from its privacy cap. -/
theorem testMatrix_bound {B : Alloc} (hb : B ∈ D.feasible) (X : Trial) (θ : Θ) (i : ι)
    {r c : ℝ} (hc : 0 ≤ c) (ht : traceQuadratic (D.J θ i) X ≤ r)
    (hu : (c • (1 : Mat) - D.testMatrix X θ i).PosSemidef) :
    Matrix.trace (B θ i * D.testMatrix X θ i) ≤ min r (c * D.budget i) := by
  have he := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) (t := D.budget i) ((hb i).2 θ)
  apply le_min
  · have h := trace_mul_mono_right (D.testMatrix_psd X θ i) he.2.1
    rw [Matrix.trace_mul_comm, Matrix.mul_one, D.testMatrix_trace] at h
    exact h.trans ht
  · have h := trace_mul_mono_right he.1 hu
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left he.2.2 hc)

theorem testMatrix_le_raw (X : Trial) (hx : (1 - X * Xᵀ).PosSemidef) (θ : Θ) (i : ι) :
    (D.J θ i - D.testMatrix X θ i).PosSemidef := by
  have hr : (CFC.sqrt (D.J θ i)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he := hx.mul_mul_conjTranspose_same (CFC.sqrt (D.J θ i))
  rw [hr.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg] at he
  exact he

variable [Fintype ι]

theorem total_ray_bound (X : Trial) {c : ℝ}
    (hu : ∀ᵐ θ ∂D.prior, ∀ B ∈ D.feasible,
      (∑ i, Matrix.trace (B θ i * D.testMatrix X θ i)) ≤ c)
    {B : Alloc} (hb : B ∈ D.feasible) :
    traceQuadratic (D.total B) X ≤ traceQuadratic D.J₀ X + c := by
  letI := D.probability
  obtain ⟨hi,he⟩ := D.quadratic_total hb X
  rw [he]
  have h := integral_mono_ae hi (integrable_const c) (hu.mono fun _ h => h B hb)
  simpa using add_le_add_right h (traceQuadratic D.J₀ X)

/-- The target form of the inverse trace bound with explicit prior and
transcript budgets. The null set may depend on X. -/
theorem target_ray (hp : D.J₀.PosDef) (L : Target) (X : Trial) {j c : ℝ}
    (hj : traceQuadratic D.J₀ X ≤ j) (hpos : 0 < j + c)
    (hu : ∀ᵐ θ ∂D.prior, ∀ B ∈ D.feasible,
      (∑ i, Matrix.trace (B θ i * D.testMatrix X θ i)) ≤ c) :
    ENNReal.ofReal (Matrix.trace (L * X) ^ 2 / (j + c)) ≤
      ⨅ B, ⨅ _ : IsFeasibleAllocation D.psd D.n D.ρ B,
        ENNReal.ofReal (Matrix.trace (L * (allocationInformation D.prior D.J₀ D.J B)⁻¹ * Lᵀ)) := by
  refine le_iInf fun B => le_iInf fun hb => ENNReal.ofReal_le_ofReal ?_
  exact inverseTrace_ray (D.total_posDef hp hb) L X hpos
    ((D.total_ray_bound X hu hb).trans (add_le_add_left hj _))


/-- Either a direct projected trace bound or an operator bound times the
site budget is enough. Thus a site orthogonal to the target may have
arbitrarily large Fisher information in the remaining directions. -/
theorem projected_trace (hp : D.J₀.PosDef) (L : Target) (W : Mat)
    (hw : Lᵀ * L = W) (hu : (1 - W).PosSemidef)
    {d j₀ b : ℝ} (hd : W.trace = d) (hd' : 0 < d)
    (hprior : (j₀ • (1 : Mat) - D.J₀).PosSemidef) (hpos : 0 < j₀ + b)
    (e : ι → ℝ) (he : ∑ i, e i ≤ d * b)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, Matrix.trace (W * D.J θ i) ≤ e i ∨
      ∃ c : ℝ, 0 ≤ c ∧ (c • (1 : Mat) - D.J θ i).PosSemidef ∧ c * D.budget i ≤ e i) :
    ENNReal.ofReal (d / (j₀ + b)) ≤
      ⨅ B, ⨅ _ : IsFeasibleAllocation D.psd D.n D.ρ B,
        ENNReal.ofReal (Matrix.trace (L * (allocationInformation D.prior D.J₀ D.J B)⁻¹ * Lᵀ)) := by
  have hw' : W.PosSemidef := by
    rw [← hw, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hx : (1 - Lᵀ * Lᵀᵀ).PosSemidef := by rwa [Matrix.transpose_transpose, hw]
  have hq (M : Mat) : traceQuadratic M Lᵀ = Matrix.trace (W * M) := by
    rw [traceQuadratic, Matrix.transpose_transpose, Matrix.trace_mul_cycle, hw]
  have hj : traceQuadratic D.J₀ Lᵀ ≤ d * j₀ := by
    rw [hq]
    have h := trace_mul_mono_right hw' hprior
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, hd, mul_comm j₀] at h
  have hne : 0 < d * j₀ + d * b := by rw [← mul_add]; exact mul_pos hd' hpos
  have hr : Matrix.trace (L * Lᵀ) ^ 2 / (d * j₀ + d * b) = d / (j₀ + b) := by
    rw [Matrix.trace_mul_comm, hw, hd, ← mul_add, pow_two]
    field_simp
  rw [← hr]
  apply D.target_ray hp L Lᵀ hj hne
  filter_upwards [hraw] with θ hθ B hb
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rcases hθ i with h | ⟨c,hc,hc',hce⟩
  · have hb' := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
      (informationProjection_idempotent _) (t := D.budget i) ((hb i).2 θ)
    have h' := trace_mul_mono_right (D.testMatrix_psd Lᵀ θ i) hb'.2.1
    rw [Matrix.trace_mul_comm, Matrix.mul_one, D.testMatrix_trace, hq] at h'
    exact h'.trans h
  · have ht : (c • (1 : Mat) - D.testMatrix Lᵀ θ i).PosSemidef := by
      simpa only [sub_add_sub_cancel] using hc'.add (D.testMatrix_le_raw Lᵀ hx θ i)
    exact (D.testMatrix_bound hb Lᵀ θ i hc le_rfl ht).trans (min_le_of_right_le hce)

end AllocationData
end FormalDP
end
