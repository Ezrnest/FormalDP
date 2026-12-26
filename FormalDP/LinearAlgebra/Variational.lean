import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import FormalDP.LinearAlgebra.Operators
import FormalDP.LinearAlgebra.GeneralizedInverse
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import FormalDP.LinearAlgebra.Factorization

/-!
# LinearAlgebra / Variational

Entrywise bounds and variational formulas control positive semidefinite matrices and their inverses.
-/

section

/-! Elementary entrywise bounds for compactness of finite-dimensional PSD order intervals.
The norm is the ordinary matrix (iterated finite-sup) norm. -/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
namespace FormalDP
variable {p : ℕ} {J K : Matrix (Fin p) (Fin p) ℝ}

/-- Positivity bounds every entry by the arithmetic mean of its two diagonal entries. -/
theorem posSemidef_abs_entry_le (hJ : J.PosSemidef) (i j : Fin p) :
    |J i j| ≤ (J i i + J j j) / 2 := by
  classical
  have hp := hJ.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hJ.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have hs : J j i = J i j := congrFun (congrFun hJ.isHermitian.eq i) j
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    Matrix.mulVec_single, single_dotProduct, one_mul,
    MulOpposite.op_one, one_smul, Matrix.col_apply] at hp hm
  rw [hs] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Loewner domination of a PSD matrix also controls the ordinary finite-sup norm. -/
theorem posSemidef_norm_le_of_difference (hJ : J.PosSemidef) (hJK : (K - J).PosSemidef) :
    ‖J‖ ≤ ‖K‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg K)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg K)).mpr
  intro j
  have hi : J i i ≤ K i i := sub_nonneg.mp (hJK.diag_nonneg (i := i))
  have hj : J j j ≤ K j j := sub_nonneg.mp (hJK.diag_nonneg (i := j))
  have hki : K i i ≤ ‖K‖ :=
    (le_abs_self _).trans ((norm_le_pi_norm (K i) i).trans (norm_le_pi_norm K i))
  have hkj : K j j ≤ ‖K‖ :=
    (le_abs_self _).trans ((norm_le_pi_norm (K j) j).trans (norm_le_pi_norm K j))
  change |J i j| ≤ ‖K‖
  linarith [posSemidef_abs_entry_le hJ i j]
end FormalDP
end

end

section

/-! Transfer the finite-dimensional range inverse to the Euclidean operator interface. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

def operatorRangeInverse {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V) : E p →L[ℝ] E p :=
  (operatorMatrix p).symm (rangeInverse ((operatorMatrix_posSemidef_iff V).mpr hV).isHermitian)

theorem operatorRangeInverse_matrix {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V) :
    operatorMatrix p (operatorRangeInverse hV) =
      rangeInverse ((operatorMatrix_posSemidef_iff V).mpr hV).isHermitian :=
  (operatorMatrix p).apply_symm_apply _

theorem operatorRangeInverse_positiveSemidefinite {V : E p →L[ℝ] E p}
    (hV : PositiveSemidefinite V) : PositiveSemidefinite (operatorRangeInverse hV) := by
  rw [← operatorMatrix_posSemidef_iff, operatorRangeInverse_matrix]
  exact rangeInverse_posSemidef ((operatorMatrix_posSemidef_iff V).mpr hV)

theorem self_comp_operatorRangeInverse_comp_self {V : E p →L[ℝ] E p}
    (hV : PositiveSemidefinite V) : (V.comp (operatorRangeInverse hV)).comp V = V := by
  apply (operatorMatrix p).injective
  rw [operatorMatrix_comp, operatorMatrix_comp, operatorRangeInverse_matrix,
    self_mul_rangeInverse_mul_self]

/-- The transported inverse solves the covariance equation on its range. -/
theorem operatorRangeInverse_solve {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {y : E p} (hy : ∃ x, V x = y) : V (operatorRangeInverse hV y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact congrArg (fun T : E p →L[ℝ] E p => T x) (self_comp_operatorRangeInverse_comp_self hV)

theorem operatorRangeInverse_comp_self_comp_operatorRangeInverse {V : E p →L[ℝ] E p}
    (hV : PositiveSemidefinite V) :
    ((operatorRangeInverse hV).comp V).comp (operatorRangeInverse hV) =
      operatorRangeInverse hV := by
  apply (operatorMatrix p).injective
  rw [operatorMatrix_comp, operatorMatrix_comp, operatorRangeInverse_matrix,
    rangeInverse_mul_self_mul_rangeInverse]

/-- Energy identity valid even when the vector is outside the covariance range. -/
theorem operatorRangeInverse_energy {V : E p →L[ℝ] E p}
    (hV : PositiveSemidefinite V) (y : E p) :
    ⟪operatorRangeInverse hV y, V (operatorRangeInverse hV y)⟫ =
      ⟪operatorRangeInverse hV y, y⟫ := by
  have heq := congrArg (fun T : E p →L[ℝ] E p => T y)
    (operatorRangeInverse_comp_self_comp_operatorRangeInverse hV)
  change operatorRangeInverse hV (V (operatorRangeInverse hV y)) =
    operatorRangeInverse hV y at heq
  rw [← ContinuousLinearMap.adjoint_inner_right,
    (operatorRangeInverse_positiveSemidefinite hV).1, heq, real_inner_comm]

/-- Any solution of the normal equation computes the same range-inverse quadratic form. -/
theorem operatorRangeInverse_inner_of_solve {V : E p →L[ℝ] E p}
    (hV : PositiveSemidefinite V) {u y : E p} (hu : V u = y) :
    ⟪operatorRangeInverse hV y, y⟫ = ⟪u, y⟫ := by
  subst y
  rw [← ContinuousLinearMap.adjoint_inner_left, hV.1,
    operatorRangeInverse_solve hV ⟨u, rfl⟩, real_inner_comm]
end FormalDP
end

end

section

/-! Exact quadratic variational formulas for singular PSD operators.
Used by `prop:unified-region-geometry` to compare information of direct sums. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {d : ℕ} {S : E d →L[ℝ] E d} {a v : E d}

/-- The residual identity behind the variational characterization; normal solutions need not be unique. -/
theorem quadratic_normal_residual (hS : PositiveSemidefinite S) (hv : S v = a) (u : E d) :
    ⟪v, a⟫ - (2 * ⟪u, a⟫ - ⟪u, S u⟫) = ⟪u - v, S (u - v)⟫ := by
  have hcross : ⟪v, S u⟫ = ⟪u, a⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hS.1, hv, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hv, hcross]
  ring

/-- Every test vector is bounded by the value at a normal solution. -/
theorem quadratic_variational_le (hS : PositiveSemidefinite S) (hv : S v = a) (u : E d) :
    2 * ⟪u, a⟫ - ⟪u, S u⟫ ≤ ⟪v, a⟫ := by
  have hn := hS.2 (u - v)
  rw [← quadratic_normal_residual hS hv u] at hn
  exact sub_nonneg.mp hn

/-- Equality holds exactly at normal solutions, including the entire singular kernel fiber. -/
theorem quadratic_variational_eq_iff (hS : PositiveSemidefinite S) (hv : S v = a) (u : E d) :
    2 * ⟪u, a⟫ - ⟪u, S u⟫ = ⟪v, a⟫ ↔ S u = a := by
  have heq := quadratic_normal_residual hS hv u
  rw [eq_comm, ← sub_eq_zero, heq, positiveSemidefinite_quadratic_zero_iff hS,
    map_sub, hv, sub_eq_zero]

/-- The variational values have an attained greatest element when the normal equation is solvable. -/
theorem quadratic_variational_isGreatest (hS : PositiveSemidefinite S) (hv : S v = a) :
    IsGreatest (Set.range (fun u : E d => 2 * ⟪u, a⟫ - ⟪u, S u⟫)) ⟪v, a⟫ := by
  constructor
  · exact ⟨v, by dsimp only; rw [hv]; ring⟩
  · rintro _ ⟨u, rfl⟩
    exact quadratic_variational_le hS hv u
end FormalDP
end

end

section

/-! Stability of attained quadratic variational values under coercive perturbations. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {d : ℕ} {S T : E d →L[ℝ] E d} {a v w : E d}

theorem normal_norm_le_of_coercive {c : ℝ} (hc : 0 < c)
    (hS : ∀ u : E d, c * ‖u‖^2 ≤ ⟪u, S u⟫) (hv : S v = a) :
    ‖v‖ ≤ ‖a‖ / c := by
  have he := hS v
  rw [hv] at he
  have hb := real_inner_le_norm v a
  apply (le_div_iff₀ hc).mpr
  by_cases hz : ‖v‖ = 0
  · simp [hz]
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

theorem normal_energy_sub_le (hS : PositiveSemidefinite S) (hv : S v = a) (hw : T w = a) :
    ⟪w, a⟫ - ⟪v, a⟫ ≤ ⟪w, (S - T) w⟫ := by
  have hb := quadratic_variational_le hS hv w
  change _ ≤ ⟪w, S w - T w⟫
  rw [inner_sub_right, hw]
  linarith

/-- A common radius and a quadratic perturbation bound control the optimal values. -/
theorem normal_energy_abs_sub_le (hS : PositiveSemidefinite S) (hT : PositiveSemidefinite T)
    (hv : S v = a) (hw : T w = a) {ε R : ℝ} (hε : 0 ≤ ε)
    (hvR : ‖v‖ ≤ R) (hwR : ‖w‖ ≤ R)
    (hd : ∀ u : E d, |⟪u, (S - T) u⟫| ≤ ε * ‖u‖^2) :
    |⟪v, a⟫ - ⟪w, a⟫| ≤ ε * R^2 := by
  have hR : 0 ≤ R := (norm_nonneg v).trans hvR
  have hb := normal_energy_sub_le hS hv hw
  have hc := normal_energy_sub_le hT hw hv
  have hvq := hd v
  have hwq := hd w
  have hvs := mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg v) hR |>.mpr hvR) hε
  have hws := mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg w) hR |>.mpr hwR) hε
  change _ ≤ ⟪v, T v - S v⟫ at hc
  change |⟪v, S v - T v⟫| ≤ _ at hvq
  rw [inner_sub_right] at hc hvq
  have hvlo := (abs_le.mp hvq).1
  have hwhi := (abs_le.mp hwq).2
  apply abs_le.mpr
  constructor <;> linarith

/-- A uniform quadratic bound controls the operator norm, including zero dimension. -/
theorem selfAdjoint_norm_le_of_quadratic {T : E d →L[ℝ] E d} (hT : T.adjoint = T)
    {C : ℝ} (hC : 0 ≤ C) (hq : ∀ x, |⟪x, T x⟫| ≤ C * ‖x‖^2) : ‖T‖ ≤ C := by
  have hs : IsSelfAdjoint T := hT
  rw [T.norm_eq_iSup_rayleighQuotient hs.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx, ContinuousLinearMap.rayleighQuotient] using hC
  · have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) 2
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, abs_div, abs_sq]
    apply (div_le_iff₀ hp).mpr
    simpa only [real_inner_comm] using hq x
end FormalDP
end

end

section

/-! Singular Rayleigh quotients for `lem:unified-directional-envelope`.
Real division interprets zero-over-zero as zero; kernel compatibility is proved explicitly. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {d : ℕ} {S : E d →L[ℝ] E d} {a v : E d}

/-- Cauchy--Schwarz for the PSD quadratic form. -/
theorem positiveSemidefinite_cross_sq_le (hS : PositiveSemidefinite S) (u v : E d) :
    ⟪u, S v⟫ ^ 2 ≤ ⟪u, S u⟫ * ⟪v, S v⟫ := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hS
  simp only [gram_inner, real_inner_self_eq_norm_sq]
  have hb := abs_real_inner_le_norm (Q u) (Q v)
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
  simpa only [sq_abs, mul_pow] using hs

/-- Zero denominator forces zero numerator when the score vector is in the covariance range. -/
theorem normal_pairing_zero_of_energy_zero (hS : PositiveSemidefinite S) (hv : S v = a)
    {u : E d} (hu : ⟪u, S u⟫ = 0) : ⟪u, a⟫ = 0 := by
  have hb := positiveSemidefinite_cross_sq_le hS u v
  rw [hv, hu, zero_mul] at hb
  exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

/-- The Rayleigh quotient is bounded by the information at a normal solution. -/
theorem normal_rayleigh_le (hS : PositiveSemidefinite S) (hv : S v = a) (u : E d) :
    ⟪u, a⟫ ^ 2 / ⟪u, S u⟫ ≤ ⟪v, a⟫ := by
  have hd := hS.2 u
  have hn : 0 ≤ ⟪v, a⟫ := hv ▸ hS.2 v
  rcases eq_or_lt_of_le hd with hz | hp
  · rw [← hz, div_zero]
    exact hn
  · apply (div_le_iff₀ hp).mpr
    have hb := positiveSemidefinite_cross_sq_le hS u v
    rw [hv] at hb
    simpa only [mul_comm] using hb

/-- A normal coefficient attains the bound, including zero information. -/
theorem normal_rayleigh_self (hv : S v = a) :
    ⟪v, a⟫ ^ 2 / ⟪v, S v⟫ = ⟪v, a⟫ := by
  rw [hv, pow_two, mul_self_div_self]

/-- The full variational Rayleigh range has an attained maximum. -/
theorem normal_rayleigh_isGreatest (hS : PositiveSemidefinite S) (hv : S v = a) :
    IsGreatest (Set.range (fun u : E d => ⟪u, a⟫ ^ 2 / ⟪u, S u⟫)) ⟪v, a⟫ :=
  ⟨⟨v, normal_rayleigh_self hv⟩, by rintro _ ⟨u, rfl⟩; exact normal_rayleigh_le hS hv u⟩
end FormalDP
end

end

noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

theorem positiveSemidefinite_isClosed :
    IsClosed {J : E p →L[ℝ] E p | PositiveSemidefinite J} := by
  have ha : IsClosed {J : E p →L[ℝ] E p | J.adjoint = J} :=
    isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id
  have hq : IsClosed {J : E p →L[ℝ] E p | ∀ h, 0 ≤ ⟪h, J h⟫} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro h
    exact isClosed_le continuous_const (continuous_const.inner (by fun_prop))
  exact ha.inter hq

/-- The PSD matrix cone is closed in the standard finite-dimensional topology. -/
theorem matrix_posSemidef_isClosed :
    IsClosed {J : Matrix (Fin p) (Fin p) ℝ | J.PosSemidef} := by
  have hc := (positiveSemidefinite_isClosed (p := p)).preimage (operatorMatrix p).symm.continuous
  have heq : {J : Matrix (Fin p) (Fin p) ℝ | J.PosSemidef} =
      (operatorMatrix p).symm ⁻¹' {A | PositiveSemidefinite A} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← operatorMatrix_posSemidef_iff,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact hc

end FormalDP
end
