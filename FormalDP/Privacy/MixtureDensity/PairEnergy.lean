import FormalDP.Privacy.PrivacyLoss

/-!
# Pairwise likelihood-ratio energy under a common reference

The two directed chi-square comparisons between the components improve
the diameter bound obtained by centering each density at one and applying
the triangle inequality. The common reference may charge sets on which
both components vanish.
-/

noncomputable section
open MeasureTheory
namespace FormalDP

/-- Clearing the two denominators gives a polynomial with two useful
sum-of-squares representations, according to the sign of u + v - 2. -/
private theorem ratio_pair_sq_le {u v a c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a * v = u) (hc : c * u = v) :
    (u - v)^2 ≤ (u - 1)^2 + (v - 1)^2 +
      (1/4 : ℝ) * (v * (a - 1)^2 + u * (c - 1)^2) := by
  rcases hu.eq_or_lt with h | hu
  · rw [← h, ← hc, ← h]
    norm_num
  rcases hv.eq_or_lt with h | hv
  · rw [← h, ← ha, ← h]
    norm_num
  have ha' : (a - 1)^2 * v^2 = (u - v)^2 := by
    rw [← mul_pow, sub_mul, ha, one_mul]
  have hc' : (c - 1)^2 * u^2 = (u - v)^2 := by
    rw [← mul_pow, sub_mul, hc, one_mul, sub_sq_comm]
  have h : 0 ≤ 8 * u * v * (u - 1) * (v - 1) + (u + v) * (u - v)^2 := by
    rcases le_total (u + v) 2 with hs | hs
    · have hn : 0 ≤ u + v - 2 * u * v := by
        nlinarith [sq_nonneg (u - v), mul_nonneg (add_pos hu hv).le (sub_nonneg.mpr hs)]
      linear_combination 2 * mul_nonneg (mul_pos hu hv).le (sq_nonneg (u + v - 2)) +
        mul_nonneg hn (sq_nonneg (u - v))
    · linear_combination 2 * sq_nonneg (u + v - 2 * u * v) +
        mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (u - v))
  apply (mul_le_mul_iff_right₀ (mul_pos hu hv)).mp
  linear_combination h / 4 - u / 4 * ha' - v / 4 * hc'

variable {X : Type*} [MeasurableSpace X]

private theorem ratio_moments_of_renyi_two {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {b : ℝ}
    (h : renyiDivergence renyiOrderTwo P Q ≤ (b : EReal)) :
    P ≪ Q ∧ MemLp (likelihoodRatio P Q) 2 Q ∧
      Integrable (fun y => (likelihoodRatio P Q y - 1)^2) Q := by
  have ha := ((renyiDivergence_le_iff_ac_integral _ _ _ _).mp h).1
  have hm := (renyiDivergence_le_iff_moment _ _ _ _).mp h
  have hl := likelihoodRatio_memLp_two P Q ha (hm.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨ha, hl, (hl.sub (memLp_const (1 : ℝ))).integrable_sq⟩

/-- Four order-two Rényi comparisons control the squared distance between
the two likelihood ratios in L²(R). No reverse domination of R is needed. -/
theorem likelihoodRatio_pair_energy_le (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] {b : ℝ}
    (hPQ : renyiDivergence renyiOrderTwo P Q ≤ (b : EReal))
    (hQP : renyiDivergence renyiOrderTwo Q P ≤ (b : EReal))
    (hPR : renyiDivergence renyiOrderTwo P R ≤ (b : EReal))
    (hQR : renyiDivergence renyiOrderTwo Q R ≤ (b : EReal)) :
    (∫ y, (likelihoodRatio P R y - likelihoodRatio Q R y)^2 ∂R) ≤
      (5/2 : ℝ) * (Real.exp b - 1) := by
  obtain ⟨aPQ, _, iPQ⟩ := ratio_moments_of_renyi_two hPQ
  obtain ⟨aQP, _, iQP⟩ := ratio_moments_of_renyi_two hQP
  obtain ⟨aPR, lP, iPR⟩ := ratio_moments_of_renyi_two hPR
  obtain ⟨aQR, lQ, iQR⟩ := ratio_moments_of_renyi_two hQR
  have i₁ := (integrable_toReal_rnDeriv_mul_iff aQR).mpr iPQ
  have i₂ := (integrable_toReal_rnDeriv_mul_iff aPR).mpr iQP
  refine (integral_mono_ae (lP.sub lQ).integrable_sq
    ((iPR.fun_add iQR).fun_add ((i₁.fun_add i₂).const_mul (1/4 : ℝ))) ?_).trans ?_
  · filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) aPQ,
      Measure.rnDeriv_mul_rnDeriv (κ := R) aQP] with y hy hy'
    apply ratio_pair_sq_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · simpa only [likelihoodRatio, Pi.mul_apply, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal hy
    · simpa only [likelihoodRatio, Pi.mul_apply, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal hy'
  · rw [integral_add (iPR.fun_add iQR) ((i₁.fun_add i₂).const_mul _), integral_add iPR iQR,
      integral_const_mul, integral_add i₁ i₂, integral_toReal_rnDeriv_mul aQR,
      integral_toReal_rnDeriv_mul aPR]
    linarith only [chiSquare_le_of_renyi_two P R hPR, chiSquare_le_of_renyi_two Q R hQR,
      chiSquare_le_of_renyi_two P Q hPQ, chiSquare_le_of_renyi_two Q P hQP]

end FormalDP
end
