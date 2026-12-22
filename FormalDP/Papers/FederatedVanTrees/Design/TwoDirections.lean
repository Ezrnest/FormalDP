import FormalDP.Papers.FederatedVanTrees.Design.RankOne

/-!
# Equal trace and unequal contrast risk

The comparison after IV.6 uses two public directions with equal weight.
We calculate both inverse contrasts and compare the actual minimax risks
in the second coordinate. The proof keeps the spectral size condition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Directional
namespace RankOne
namespace TwoDirections
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

def vector (x y : ℝ) : E 2 := WithLp.toLp 2 ![x, y]

def directions (β : ℝ) : Fin 2 → E 2 :=
  ![vector 1 0, vector (Real.cos β) (Real.sin β)]

theorem norm_direction (β : ℝ) (i : Fin 2) : ‖directions β i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, one_pow, Fin.sum_univ_two]
  fin_cases i <;> simp [directions, vector, Real.cos_sq_add_sin_sq]

def info (W β : ℝ) : Mat :=
  !![W * (1 + Real.cos β^2), W * (Real.cos β * Real.sin β);
     W * (Real.cos β * Real.sin β), W * Real.sin β^2]

theorem design_eq {W : ℝ} (β : ℝ) (w : Fin 2 → ℝ) (hw : ∀ i, w i = W) :
    design (directions β) w = info W β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [info,design, Fin.sum_univ_two, Matrix.smul_apply, directionMatrix_apply,
      directions, vector, hw] <;> first | ring1 | left; ring1

theorem trace (W β : ℝ) : (info W β).trace = 2 * W := by
  simp [info, Matrix.trace, Fin.sum_univ_two]
  linear_combination W * Real.cos_sq_add_sin_sq β

theorem orthogonal (W : ℝ) : info W (Real.pi / 2) = W • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [info, Matrix.smul_apply]

theorem spectrum {W a β : ℝ} (hW : 0 ≤ W)
    (hs : 4 * (a^2)⁻¹ ≤ W * Real.sin β^2) :
    (info W β - (a^2)⁻¹ • (1 : Mat)).PosSemidef := by
  have he : info W β - (a^2)⁻¹ • (1 : Mat) =
      (W / 2) • directionMatrix (vector (2 * Real.cos β) (Real.sin β)) +
      (W * Real.sin β^2 / 2) • directionMatrix (vector 1 0) +
      (W * Real.sin β^2 / 2 - (a^2)⁻¹) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [info, Matrix.smul_apply, directionMatrix_apply, vector] <;> try ring1
    linear_combination -W * Real.cos_sq_add_sin_sq β
  rw [he]
  refine (((directionMatrix_posSemidef _).smul (by positivity)).add
    ((directionMatrix_posSemidef _).smul (by positivity))).add (Matrix.PosSemidef.one.smul ?_)
  linarith [show 0 ≤ (a^2)⁻¹ by positivity]

theorem inverse_contrast {W β : ℝ} (hW : 0 < W) (hs : 0 < Real.sin β) :
    (info W β)⁻¹ 1 1 = (1 + Real.cos β^2) / (W * Real.sin β^2) := by
  let c := Real.cos β
  let s := Real.sin β
  let A : Mat := !![W⁻¹, -(c / (W * s)); -(c / (W * s)), (1 + c^2) / (W * s^2)]
  have he : info W β * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [info, A, c, s, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [Matrix.inv_eq_right_inv he]
  rfl

def second : E 2 →L[ℝ] E 1 where
  toFun x := WithLp.toLp 2 fun _ => x 1
  map_add' := by intro x y; ext i; rfl
  map_smul' := by intro a x; ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => PiLp.continuous_apply 2 _ 1)

private theorem second_matrix (i : Fin 1) (j : Fin 2) :
    rectangularOperatorMatrix second i j = if j = 1 then 1 else 0 := by
  rw [rectangularOperatorMatrix_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real]
  simp [second, EuclideanSpace.basisFun_apply, eq_comm]

private theorem second_trace (A : Mat) :
    let R := rectangularOperatorMatrix second
    Matrix.trace (R * A * Rᵀ) = A 1 1 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, second_matrix]

theorem contrast_scale {β W : ℝ} (hβ : 0 < β) (hb : β ≤ Real.pi / 4) (hW : 0 < W) :
    W⁻¹ / β^2 ≤ (info W β)⁻¹ 1 1 ∧
      (info W β)⁻¹ 1 1 ≤ (Real.pi^2 / 2) * (W⁻¹ / β^2) := by
  have hs := Real.mul_le_sin hβ.le (by linarith [Real.pi_pos])
  have hp := lt_of_lt_of_le (by positivity : 0 < 2 / Real.pi * β) hs
  rw [inverse_contrast hW hp]
  constructor
  · rw [← one_div, div_div]
    have hsin := Real.sin_le hβ.le
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ 2 / (W * (2 / Real.pi * β)^2) := by
      gcongr
      nlinarith [Real.cos_sq_add_sin_sq β, sq_nonneg (Real.sin β)]
    _ = _ := by field_simp

variable (n : Fin 2 → ℕ) {ρ : Fin 2 → ℝ} {a C W β : ℝ}
    (ha : 0 < a) (hu : a * maxLength (directions β) ≤ 1/2)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (hw : ∀ i, weights n ρ i = W)

def risk (n : Fin 2 → ℕ) (ρ : Fin 2 → ℝ) (a β : ℝ) : ℝ≥0∞ :=
  federatedMinimaxRisk (X := fun _ => Bool) n ρ (cube 2 a) (records (directions β) n) second

include ha hu hρ hC hw in
/-- Each direction is observed by one client of precision W. This bound
applies at a right angle as well as in the nearly collinear regime. -/
theorem contrast_risk (hW : 0 < W) (hb : 0 < Real.sin β)
    (hs : 4 * (a^2)⁻¹ ≤ W * Real.sin β^2) :
    let V := (1 + Real.cos β^2) / (W * Real.sin β^2)
    ENNReal.ofReal (V / (Real.pi^2 + 4 * factor C)) ≤ risk n ρ a β ∧
      risk n ρ a β ≤ ENNReal.ofReal V := by
  have he := design_eq β _ hw
  have h := linear (directions β) n ha hu hρ hC (by rw [he]; exact spectrum hW.le hs) second
  dsimp only at h
  rw [he, second_trace, inverse_contrast hW hb] at h
  exact h


private theorem orthogonal_width (a : ℝ) (ha : 0 < a) {β : ℝ}
    (hu : a * maxLength (directions β) ≤ 1/2) :
    a * maxLength (directions (Real.pi / 2)) ≤ 1/2 := by
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply Finset.sup'_le
  intro i _
  refine le_trans ?_ (Finset.le_sup'
    (fun k => ∑ j, |directions β k j|) (Finset.mem_univ (0 : Fin 2)))
  fin_cases i <;> simp [Fin.sum_univ_two, directions, vector]

include ha hu hρ hC hw in
/-- The order β⁻² separation holds for the minimax risks of the two
experiments with two clients. All constants are explicit. -/
theorem equal_trace_risk (hβ : 0 < β) (hb : β ≤ Real.pi / 4)
    (hs : 4 * (a^2)⁻¹ ≤ W * Real.sin β^2) :
    let k := Real.pi^2 + 4 * factor C
    let R₀ := risk n ρ a (Real.pi / 2)
    (design (directions β) (weights n ρ)).trace =
      (design (directions (Real.pi / 2)) (weights n ρ)).trace ∧
    ENNReal.ofReal ((k * β^2)⁻¹) * R₀ ≤ risk n ρ a β ∧
      risk n ρ a β ≤ ENNReal.ofReal (k * Real.pi^2 / (2 * β^2)) * R₀ := by
  intro k R₀
  have hp := Real.mul_le_sin hβ.le (by linarith [Real.pi_pos])
  have hs' := lt_of_lt_of_le (by positivity : 0 < 2 / Real.pi * β) hp
  have hW : 0 < W := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity : 0 < 4 * (a^2)⁻¹) hs) (sq_nonneg _)
  have hk : 0 < k := by unfold k; have := factor_pos C; positivity
  have ho : 4 * (a^2)⁻¹ ≤ W * Real.sin (Real.pi / 2)^2 := by
    rw [Real.sin_pi_div_two, one_pow, mul_one]
    exact hs.trans (mul_le_of_le_one_right hW.le
      (by nlinarith [Real.cos_sq_add_sin_sq β, sq_nonneg (Real.cos β)]))
  have hr := contrast_risk n ha hu hρ hC hw hW hs' hs
  have hr' := contrast_risk n ha (orthogonal_width a ha hu) hρ hC hw hW
    (by rw [Real.sin_pi_div_two]; norm_num) ho
  have hv := contrast_scale hβ hb hW
  rw [inverse_contrast hW hs'] at hv
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_pow (by decide : 2 ≠ 0),
    add_zero, one_pow, mul_one, one_div] at hr'
  refine ⟨by rw [design_eq _ _ hw, design_eq _ _ hw, trace, trace], ?_, ?_⟩
  · refine (mul_le_mul_right hr'.2 _).trans (le_trans ?_ hr.1)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = W⁻¹ / β^2 / k := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hv.1 hk.le
  refine hr.2.trans (le_trans ?_ (mul_le_mul_right hr'.1 _))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply hv.2.trans
  change _ ≤ k * Real.pi^2 / (2 * β^2) * (W⁻¹ / k)
  exact le_of_eq (by field_simp)


end TwoDirections
end RankOne
end FormalDP
end
