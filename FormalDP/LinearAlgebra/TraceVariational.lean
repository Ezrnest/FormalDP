import FormalDP.LinearAlgebra.InverseGeometry

/-!
# Rectangular trace variational formula and optimality

A convex mixture and continuity of inversion give the supporting
functional at a minimizer, without a derivative or a minimax theorem.
-/

noncomputable section
open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
variable {p q : ℕ} {M N : Matrix (Fin p) (Fin p) ℝ}
    (L : Matrix (Fin q) (Fin p) ℝ)
local notation "Trial" => Matrix (Fin p) (Fin q) ℝ

/-- The nonnegative quadratic term when M is positive semidefinite. -/
def traceQuadratic (M : Matrix (Fin p) (Fin p) ℝ) (X : Trial) : ℝ :=
  Matrix.trace (Xᵀ * M * X)

theorem traceQuadratic_nonneg (hm : M.PosSemidef) (X : Trial) :
    0 ≤ traceQuadratic M X := by
  simpa only [traceQuadratic, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hm.conjTranspose_mul_mul_same X).trace_nonneg

theorem traceQuadratic_affine (M N : Matrix (Fin p) (Fin p) ℝ) (X : Trial) (a b : ℝ) :
    traceQuadratic (a • M + b • N) X = a * traceQuadratic M X + b * traceQuadratic N X := by
  simp [traceQuadratic, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]

theorem traceQuadratic_convex (hm : M.PosSemidef) :
    ConvexOn ℝ Set.univ (traceQuadratic (q := q) M) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ a b ha hb he
  have hn := mul_nonneg (mul_nonneg ha hb) (traceQuadratic_nonneg hm (X - Y))
  simp only [traceQuadratic, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub] at hn
  simp [traceQuadratic, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_smul]
  linear_combination hn + (a * Matrix.trace (Xᵀ * M * X) + b * Matrix.trace (Yᵀ * M * Y)) * he

/-- Finite-dimensional saddle function for rectangular targets. -/
def traceReward (M : Matrix (Fin p) (Fin p) ℝ) (X : Trial) :=
  2 * Matrix.trace (L * X) - traceQuadratic M X

theorem traceReward_concave (hm : M.PosSemidef) : ConcaveOn ℝ Set.univ (traceReward L M) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ a b ha hb he
  have h := (traceQuadratic_convex hm).2 (Set.mem_univ X) (Set.mem_univ Y) ha hb he
  simp only [smul_eq_mul] at h
  simp [traceReward, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
  linarith

private theorem solution_left (h : M.PosDef) : (M⁻¹ * Lᵀ)ᵀ * M = L := by
  have hi : (M⁻¹)ᵀ = M⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.inv.isHermitian.eq
  rw [Matrix.transpose_mul, hi, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), Matrix.mul_one]

theorem traceReward_eq (h : M.PosDef) :
    traceReward L M (M⁻¹ * Lᵀ) = Matrix.trace (L * M⁻¹ * Lᵀ) := by
  rw [traceReward, traceQuadratic, solution_left L h, ← Matrix.mul_assoc]
  ring

/-- Positive definiteness makes the trace quadratic definite, even for
a rectangular trial with any number of columns. -/
theorem traceQuadratic_eq_zero_iff (h : M.PosDef) (X : Trial) :
    traceQuadratic M X = 0 ↔ X = 0 := by
  let R := CFC.sqrt M
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : R * R = M := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  have hq : traceQuadratic M X = Matrix.trace ((R * X)ᴴ * (R * X)) := by
    rw [Matrix.conjTranspose_mul, hr.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      traceQuadratic, Matrix.mul_assoc, Matrix.mul_assoc Xᵀ R, ← Matrix.mul_assoc R, he]
  rw [hq, (Matrix.posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff,
    Matrix.conjTranspose_mul_self_eq_zero]
  constructor
  · intro hx
    have hm : M * X = 0 := by rw [← he, Matrix.mul_assoc, hx, Matrix.mul_zero]
    have hi := congrArg (M⁻¹ * ·) hm
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
      Matrix.one_mul, Matrix.mul_zero] at hi
  · rintro rfl
    exact Matrix.mul_zero _

/-- The gap in the rectangular trace variational formula is exactly
the squared distance in the information metric. -/
theorem traceReward_gap (h : M.PosDef) (X : Trial) :
    Matrix.trace (L * M⁻¹ * Lᵀ) - traceReward L M X =
      traceQuadratic M (X - M⁻¹ * Lᵀ) := by
  let Y := M⁻¹ * Lᵀ
  have hy : Yᵀ * M = L := solution_left L h
  have hc : Matrix.trace (Xᵀ * M * Y) = Matrix.trace (L * X) := by
    have hm : Mᵀ = M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact h.isHermitian.eq
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul Xᵀ M,
      Matrix.transpose_transpose, hm, ← Matrix.mul_assoc, hy]
  change _ - _ = traceQuadratic M (X - Y)
  rw [traceQuadratic, Matrix.transpose_sub, Matrix.sub_mul, hy, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hc,
    show L * Y = L * M⁻¹ * Lᵀ from (Matrix.mul_assoc _ _ _).symm]
  unfold traceReward traceQuadratic
  ring

theorem traceReward_le (h : M.PosDef) (X : Trial) :
    traceReward L M X ≤ Matrix.trace (L * M⁻¹ * Lᵀ) := by
  rw [← sub_nonneg, traceReward_gap L h]
  exact traceQuadratic_nonneg h.posSemidef _

theorem traceReward_eq_iff (h : M.PosDef) (X : Trial) :
    traceReward L M X = Matrix.trace (L * M⁻¹ * Lᵀ) ↔ X = M⁻¹ * Lᵀ := by
  rw [eq_comm, ← sub_eq_zero, traceReward_gap L h, traceQuadratic_eq_zero_iff h, sub_eq_zero]


/-- The support condition at a minimizer. Interpolate towards N, evaluate
the perturbed variational optimum, then let its weight tend to zero. -/
theorem inverseTrace_support {K : Set (Matrix (Fin p) (Fin p) ℝ)} (hk : Convex ℝ K)
    (hp : ∀ A ∈ K, A.PosDef) (hm : M ∈ K)
    (ho : ∀ A ∈ K, Matrix.trace (L * M⁻¹ * Lᵀ) ≤ Matrix.trace (L * A⁻¹ * Lᵀ))
    (hn : N ∈ K) :
    traceQuadratic N (M⁻¹ * Lᵀ) ≤ traceQuadratic M (M⁻¹ * Lᵀ) := by
  let A := fun t : ℝ => (1 - t) • M + t • N
  let X := fun t : ℝ => (A t)⁻¹ * Lᵀ
  have ha : Tendsto A (𝓝[>] 0) (𝓝 M) := by
    have hc : Continuous A := by unfold A; fun_prop
    simpa [A] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hx : Tendsto X (𝓝[>] 0) (𝓝 (M⁻¹ * Lᵀ)) :=
    let hf : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B * Lᵀ) := by fun_prop
    (hf.tendsto _).comp ((posDef_inverse_continuousAt (hp M hm)).tendsto.comp ha)
  have hc (B : Matrix (Fin p) (Fin p) ℝ) : Continuous (traceQuadratic (q := q) B) := by
    unfold traceQuadratic
    fun_prop
  apply le_of_tendsto_of_tendsto (((hc N).tendsto _).comp hx) (((hc M).tendsto _).comp hx)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht hu
  have ht' : 0 < t := ht
  have hh : A t ∈ K := hk hm hn (sub_nonneg.mpr (le_of_lt hu)) ht'.le (sub_add_cancel _ _)
  have he : traceReward L M (X t) ≤ traceReward L (A t) (X t) :=
    (traceReward_le L (hp M hm) (X t)).trans ((ho (A t) hh).trans_eq
      (traceReward_eq L (hp (A t) hh)).symm)
  rw [traceReward, traceReward, show A t = (1 - t) • M + t • N from rfl, traceQuadratic_affine] at he
  change traceQuadratic N (X t) ≤ traceQuadratic M (X t)
  exact le_of_mul_le_mul_left (by linarith : t * traceQuadratic N (X t) ≤ t * traceQuadratic M (X t)) ht'

/-- The converse holds without convexity. -/
theorem inverseTrace_le_of_support (hm : M.PosDef) (hn : N.PosDef)
    (hs : traceQuadratic N (M⁻¹ * Lᵀ) ≤ traceQuadratic M (M⁻¹ * Lᵀ)) :
    Matrix.trace (L * M⁻¹ * Lᵀ) ≤ Matrix.trace (L * N⁻¹ * Lᵀ) := by
  rw [← traceReward_eq L hm]
  exact (sub_le_sub_left hs _).trans (traceReward_le L hn _)

/-- Variational identity for any rectangular target. The supremum is
attained at the unique solution of M X = Lᵀ. -/
theorem traceReward_isGreatest (h : M.PosDef) :
    IsGreatest (Set.range (traceReward L M)) (Matrix.trace (L * M⁻¹ * Lᵀ)) := by
  refine ⟨⟨M⁻¹ * Lᵀ,traceReward_eq L h⟩,?_⟩
  rintro _ ⟨X,rfl⟩
  exact traceReward_le L h X

theorem traceReward_iSup (h : M.PosDef) :
    Matrix.trace (L * M⁻¹ * Lᵀ) = ⨆ X : Trial, traceReward L M X :=
  (traceReward_isGreatest L h).csSup_eq.symm

/-- `eq:inverse-trace-variational`, with no restriction on the trial
matrix, including when the dimension is zero. -/
theorem inverseTrace_variational (h : M.PosDef) :
    Matrix.trace M⁻¹ = ⨆ X : Matrix (Fin p) (Fin p) ℝ,
      2 * Matrix.trace X - Matrix.trace (Xᵀ * M * X) := by
  simpa only [traceReward,traceQuadratic,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    using traceReward_iSup (1 : Matrix (Fin p) (Fin p) ℝ) h

/-- A one-parameter family of trials gives a trace ratio lower bound. -/
theorem inverseTrace_ray {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) (L : Matrix (Fin q) (Fin p) ℝ) (X : Trial)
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

/-- The trace Cauchy–Schwarz bound from the identity test matrix. -/
theorem dim_sq_div_trace_le_trace_inv {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (p : ℝ)^2 / S.trace ≤ S⁻¹.trace := by
  by_cases hp : p = 0
  · subst p
    simp
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  simpa using inverseTrace_ray hS (1 : Matrix (Fin p) (Fin p) ℝ) 1 hS.trace_pos (by simp [traceQuadratic])

end FormalDP
end
