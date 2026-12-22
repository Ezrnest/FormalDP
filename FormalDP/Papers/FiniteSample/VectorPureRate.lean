import FormalDP.Papers.FiniteSample.VectorPacking
import FormalDP.Papers.FiniteSample.VectorNoise

/-! Bounded-vector minimax rates under pure differential privacy. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

private theorem vectorPure_capped_privacy {D A : ℝ} (hD : 0 < D) (hA : 0 < A) :
    D ^ 2 / (max D A) ^ 2 = min 1 (D ^ 2 / A ^ 2) := by
  rcases le_total A D with h | h
  · rw [max_eq_left h, div_self (pow_ne_zero 2 hD.ne'), min_eq_left]
    exact (le_div_iff₀ (sq_pos_of_pos hA)).2 (by
      simpa using (sq_le_sq₀ hA.le hD.le).2 h)
  · rw [max_eq_right h, min_eq_right]
    exact (div_le_one₀ (sq_pos_of_pos hA)).2 ((sq_le_sq₀ hD.le hA.le).2 h)

private theorem vectorPureRate_lower_of_terms {D A N : ℝ} {R : ℝ≥0∞}
    (hD : 0 < D) (hA : 0 < A) (hN : 0 < N)
    (hs : ENNReal.ofReal (D / (64 * N)) ≤ R)
    (hp : ENNReal.ofReal (D ^ 3 / (16384 * (max D A) ^ 2)) ≤ R) :
    ENNReal.ofReal (D * min 1 (1 / N + D ^ 2 / A ^ 2) / 32768) ≤ R := by
  let s := 1 / N
  let b := D ^ 2 / A ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hclip : min 1 (s + b) ≤ s + min 1 b := by
    rcases le_total b 1 with h | h
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
  have hsam : ENNReal.ofReal (D * s / 16384) ≤ R := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hs
    dsimp [s]
    field_simp
    linarith
  have hpri : ENNReal.ofReal (D * min 1 b / 16384) ≤ R := by
    have he : D * min 1 b / 16384 = D ^ 3 / (16384 * (max D A) ^ 2) := by
      rw [← vectorPure_capped_privacy hD hA]
      ring
    rwa [he]
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
  have hreal : 2 * (D * min 1 (s + b) / 32768) ≤ D * s / 16384 + D * min 1 b / 16384 := by
    have h := mul_le_mul_of_nonneg_left hclip hD.le
    linarith
  calc
    _ = ENNReal.ofReal (2 * (D * min 1 (s + b) / 32768)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (D * s / 16384 + D * min 1 b / 16384) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ D * s / 16384)
        (by exact div_nonneg (mul_nonneg hD.le (le_min zero_le_one hb)) (by norm_num)),
        two_mul]
      exact add_le_add hsam hpri

/-- Pure differential privacy gives matching rates on all three
full record domains. The exact all-zero branch is `vectorMinimaxRisk_zero_scale`. -/
theorem vectorMinimaxRisk_pure_rate (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let A := vectorMeanPrivacyScale n ε 0
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) ^ 2 / A ^ 2)
    (ENNReal.ofReal ((d : ℝ) * a / 32768) ≤ vectorSignMinimaxRisk d n ε 0 ∧
      vectorSignMinimaxRisk d n ε 0 ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal ((d : ℝ) * a / 32768) ≤ vectorCubeMinimaxRisk d n ε 0 ∧
      vectorCubeMinimaxRisk d n ε 0 ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (a / 32768) ≤ vectorBallMinimaxRisk d n ε 0 ∧
      vectorBallMinimaxRisk d n ε 0 ≤ ENNReal.ofReal (2048 * a)) := by
  dsimp
  let A := vectorMeanPrivacyScale n ε 0
  let a := min 1 (1 / (n : ℝ) + (d : ℝ) ^ 2 / A ^ 2)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < A := by
    dsimp [A, vectorMeanPrivacyScale]
    rw [add_zero]
    exact mul_pos hN (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hs := vectorSignMinimaxRisk_sampling_lower d n hn ε 0
  have hp := vectorSignMinimaxRisk_pure_packing_lower d n hd hε.le
  have hsign : ENNReal.ofReal ((d : ℝ) * a / 32768) ≤ vectorSignMinimaxRisk d n ε 0 :=
    vectorPureRate_lower_of_terms hD hA hN hs hp
  have hcube := hsign.trans (vectorSignMinimaxRisk_le_cube d n hε.le (δ := 0) le_rfl)
  have hball : ENNReal.ofReal (a / 32768) ≤ vectorBallMinimaxRisk d n ε 0 := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε.le (δ := 0) le_rfl)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((d : ℝ) * a / 32768) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hD,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hsign _
  have hu := vectorMinimaxRisk_logRate_upper d n hd hn hε.le hε1 le_rfl
    zero_le_one hA
  simp only [vectorMeanPrivacyLog, if_true, ← pow_two] at hu
  exact ⟨⟨hsign, hu.1⟩, ⟨hcube, hu.2.1⟩, ⟨hball, hu.2.2⟩⟩

end FormalDP
end
