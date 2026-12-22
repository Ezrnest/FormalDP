import FormalDP.Statistics.Models.BernoulliSample
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Exact differentiation and local lower bounds for binomial tails. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

/-- Binomial upper-tail probability as a polynomial in the Bernoulli parameter. -/
def binomialTailMass (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), bernoulliCountMass n p j * (if k ≤ j.val then 1 else 0)

/-- The polynomial is the actual probability of the threshold event for the
sample's count, including parameter endpoints. -/
theorem bernoulliSampleLaw_positiveCount_tail (n k : ℕ) (p : Icc (0 : ℝ) 1) :
    ((bernoulliSampleLaw n p).map bernoulliPositiveCount) {j | k ≤ j.val} =
      ENNReal.ofReal (binomialTailMass n k p) := by
  classical
  have hset : {j : Fin (n + 1) | k ≤ j.val} =
      (↑(Finset.univ.filter fun j : Fin (n + 1) => k ≤ j.val) : Set (Fin (n + 1))) := by
    ext j
    simp
  rw [hset, ← sum_measure_singleton]
  simp_rw [bernoulliSampleLaw_map_positiveCount_singleton]
  unfold binomialTailMass
  rw [← ENNReal.ofReal_sum_of_nonneg
    (s := Finset.univ.filter fun j : Fin (n + 1) => k ≤ j.val)
    (f := fun j : Fin (n + 1) => bernoulliCountMass n p j)
    (fun j _ => bernoulliCountMass_nonneg n p.property.1 p.property.2 j),
    Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The exact derivative of a binomial tail probability.
The analytic estimate on its right hand side is a separate statement. -/
theorem hasDerivAt_binomialTailMass (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt (binomialTailMass (n + 1) k)
      ((n + 1 : ℝ) * bernoulliCountMass n p (k - 1)) p := by
  let a : ℕ → ℝ := fun j => if k ≤ j then 1 else 0
  let z : Fin (n + 1) := ⟨k - 1, by omega⟩
  have h := HasDerivAt.sum fun (j : Fin (n + 2)) (_ : j ∈ Finset.univ) =>
    (hasDerivAt_bernoulliCountMass (n + 1) j hp hp' (by omega)).mul_const (a j)
  have he : (∑ j : Fin (n + 2), fun t => bernoulliCountMass (n + 1) t j * a j) =
      binomialTailMass (n + 1) k := by
    funext t
    simp only [Finset.sum_apply, binomialTailMass, a]
  rw [he, Nat.cast_add, Nat.cast_one, bernoulliCountMass_weightedDerivative n hp hp' a] at h
  have he' (j : Fin (n + 1)) : a (j.val + 1) - a j = if j = z then 1 else 0 := by
    by_cases hj : j = z
    · subst j
      have hx : k ≤ z.val + 1 := by dsimp [z]; omega
      have hy : ¬ k ≤ z.val := by dsimp [z]; omega
      simp [a, hx, hy]
    · have hx : j.val ≠ z.val := fun h => hj (Fin.ext h)
      by_cases h : k ≤ j.val
      · have h' : k ≤ j.val + 1 := by omega
        simp [a, h, h', hj]
      · have h' : ¬ k ≤ j.val + 1 := by dsimp [z] at hx; omega
        simp [a, h, h', hj]
  simp_rw [he', mul_ite, mul_one, mul_zero] at h
  simpa [Finset.sum_ite_eq', z] using h

private theorem binomial_log_choose_factorial (m r : ℕ) (hr : r ≤ m) :
    Real.log (m.choose r : ℝ) + Real.log (r.factorial : ℝ) +
        Real.log ((m - r).factorial : ℝ) = Real.log (m.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hr
  have hc : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast h
  have hcp : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [← Real.log_mul hcp.ne' (by positivity), ← Real.log_mul (by positivity) (by positivity), hc]

private theorem log_stirling_upper (m : ℕ) (hm : 0 < m) :
    Real.log (Stirling.stirlingSeq m) ≤ Real.log (Stirling.stirlingSeq 1) := by
  cases m with
  | zero => omega
  | succ m => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)

private theorem binomial_log_weight_lower {m r : ℕ} (hr : 0 < r) (hrm : r < m)
    {p C : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hdev : ((r : ℝ) - (m : ℝ) * p) ^ 2 ≤ C * (m : ℝ) * p * (1 - p)) :
    Real.log (bernoulliCountMass m p r * Real.sqrt (2 * (m : ℝ))) ≥
      Real.log (Real.sqrt Real.pi) - 2 * Real.log (Stirling.stirlingSeq 1) - C := by
  let s := m - r
  have hs : 0 < s := by dsimp [s]; omega
  have hmr : r ≤ m := hrm.le
  have hms : s ≤ m := Nat.sub_le ..
  have hm : 0 < m := by omega
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : (r : ℝ) + (s : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_of_le hmr
  have hp₀ : 0 < 1 - p := sub_pos.mpr hp'
  have hchoose : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hmr
  have hweight := bernoulliCountMass_pos m hp hp' r hmr
  have hL := Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hm.ne')
  have hR := log_stirling_upper r hr
  have hS := log_stirling_upper s hs
  have hlc := binomial_log_choose_factorial m r hmr
  change Real.log (m.choose r : ℝ) + Real.log (r.factorial : ℝ) +
    Real.log (s.factorial : ℝ) = _ at hlc
  have hlmass : Real.log (bernoulliCountMass m p r) = Real.log (m.choose r : ℝ) +
      (r : ℝ) * Real.log p + (s : ℝ) * Real.log (1 - p) := by
    unfold bernoulliCountMass
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hchoose.ne' (by positivity),
      Real.log_pow, Real.log_pow]
  have hexp (a : ℕ) (ha : 0 < a) :
      Real.log (Stirling.stirlingSeq a) = Real.log (a.factorial : ℝ) -
        Real.log (2 * (a : ℝ)) / 2 - (a : ℝ) * (Real.log a - 1) := by
    rw [Stirling.log_stirlingSeq_formula, Real.log_div (by positivity) (by positivity), Real.log_exp]
    ring
  rw [hexp m hm] at hL
  rw [hexp r hr] at hR
  rw [hexp s hs] at hS
  have hlog_r := Real.log_le_log (show (0 : ℝ) < 2 * r by positivity)
    (show (2 : ℝ) * r ≤ 2 * m by gcongr)
  have hlog_s := Real.log_le_log (show (0 : ℝ) < 2 * s by positivity)
    (show (2 : ℝ) * s ≤ 2 * m by gcongr)
  have hd₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / ((m : ℝ) * p) by positivity)
  have hd₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / ((m : ℝ) * (1 - p)) by positivity)
  rw [Real.log_div hr₀.ne' (by positivity), Real.log_mul hm₀.ne' hp.ne'] at hd₁
  rw [Real.log_div hs₀.ne' (by positivity), Real.log_mul hm₀.ne' hp₀.ne'] at hd₂
  have hquad : (r : ℝ) * ((r : ℝ) / ((m : ℝ) * p) - 1) +
      (s : ℝ) * ((s : ℝ) / ((m : ℝ) * (1 - p)) - 1) =
        ((r : ℝ) - (m : ℝ) * p) ^ 2 / ((m : ℝ) * p * (1 - p)) := by
    rw [show (s : ℝ) = (m : ℝ) - (r : ℝ) by linarith]
    field_simp
    ring
  have hentropy : (r : ℝ) * (Real.log r - Real.log m - Real.log p) +
      (s : ℝ) * (Real.log s - Real.log m - Real.log (1 - p)) ≤ C := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hd₁ hr₀.le)
      (mul_le_mul_of_nonneg_left hd₂ hs₀.le)
    rw [hquad] at h
    exact (by linarith only [h] : _ ≤ _).trans
      ((div_le_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using hdev))
  have hlog_sqrt : Real.log (Real.sqrt (2 * (m : ℝ))) = Real.log (2 * (m : ℝ)) / 2 :=
    Real.log_sqrt (by positivity)
  rw [ge_iff_le, Real.log_mul hweight.ne' (by positivity), hlmass, hlog_sqrt]
  have hMlog : ((r : ℝ) + (s : ℝ)) * Real.log m = (m : ℝ) * Real.log m := by rw [hsum]
  nlinarith only [hL, hR, hS, hlog_r, hlog_s, hMlog, hsum, hentropy, hlc]

/-- The local derivative is uniformly bounded below by an
absolute positive multiple of `√n`. -/
theorem binomialTailMass_local_derivative_lower :
    ∃ c > (0 : ℝ), ∀ (n k : ℕ) (p q t : ℝ), 16 ≤ n →
      1 / 4 ≤ p → p ≤ t → t ≤ q → q ≤ 3 / 4 →
      q - p ≤ 1 / (8 * Real.sqrt (n : ℝ)) →
      |(k : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) / 8 →
      ∃ d, HasDerivAt (binomialTailMass n k) d t ∧
        d = (n : ℝ) * bernoulliCountMass (n - 1) t (k - 1) ∧
        c * Real.sqrt (n : ℝ) ≤ d := by
  let B := Real.log (Real.sqrt Real.pi) - 2 * Real.log (Stirling.stirlingSeq 1) - 8
  refine ⟨Real.exp B / 2, by positivity, ?_⟩
  intro n k p q t hn hp hpt htq hq hwidth hk
  have hn₀ : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ₀ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hρ₄ : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h : Real.sqrt (16 : ℝ) = 4 := by simp [show (16 : ℝ) = 4 ^ 2 by norm_num]
    rw [← h]
    exact Real.sqrt_le_sqrt hn₀
  have hρsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hρn : Real.sqrt (n : ℝ) / 8 ≤ (n : ℝ) / 32 := by nlinarith
  have htk : 1 / 4 ≤ t := hp.trans hpt
  have htk' : t ≤ 3 / 4 := htq.trans hq
  have ht : 0 < t := by linarith
  have ht' : t < 1 := by linarith
  have hpN : (n : ℝ) / 4 ≤ (n : ℝ) * p := by nlinarith
  have hpN' : (n : ℝ) * p ≤ 3 * (n : ℝ) / 4 := by
    have hp' := (hpt.trans htq).trans hq
    nlinarith
  have hk' := abs_le.mp hk
  have hk₂ : (2 : ℕ) ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith [hk'.1]
    exact_mod_cast this
  have hkn : k < n := by
    have : (k : ℝ) < n := by linarith [hk'.2]
    exact_mod_cast this
  have hnCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa only [Nat.cast_one] using
      (Nat.cast_sub (show (1 : ℕ) ≤ n by omega) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
  have hkCast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa only [Nat.cast_one] using
      (Nat.cast_sub (show (1 : ℕ) ≤ k by omega) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
  have hqt : 0 ≤ t - p := sub_nonneg.mpr hpt
  have hptScale : (n : ℝ) * (t - p) ≤ Real.sqrt (n : ℝ) / 8 := by
    have hw : t - p ≤ 1 / (8 * Real.sqrt (n : ℝ)) := (by linarith : t - p ≤ q - p).trans hwidth
    have hprod := (le_div_iff₀ (show 0 < 8 * Real.sqrt (n : ℝ) by positivity)).1 hw
    have hm := mul_le_mul_of_nonneg_right hprod hρ₀.le
    nlinarith only [hm, congrArg (fun x : ℝ => 8 * (t - p) * x) hρsq]
  have hdev : |((k - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * t| ≤ Real.sqrt (n : ℝ) / 2 := by
    rw [hkCast, hnCast, abs_le]
    constructor <;> nlinarith [hk'.1, hk'.2]
  have hdevsq : (((k - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * t) ^ 2 ≤ (n : ℝ) / 4 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ Real.sqrt (n : ℝ) / 2 by positivity)).2 hdev
    rwa [sq_abs, div_pow, hρsq, show (2 : ℝ) ^ 2 = 4 by norm_num] at hh
  have hprod : (1 : ℝ) / 16 ≤ t * (1 - t) := by
    have ht'' : 1 / 4 ≤ 1 - t := by linarith
    calc
      _ = (1 / 4 : ℝ) * (1 / 4) := by norm_num
      _ ≤ _ := mul_le_mul htk ht'' (by norm_num) ht.le
  have hN : (n : ℝ) / 4 ≤ 8 * ((n - 1 : ℕ) : ℝ) * t * (1 - t) := by
    have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8 * ((n - 1 : ℕ) : ℝ) by positivity)
    rw [hnCast] at hh ⊢
    nlinarith
  have hlog := binomial_log_weight_lower (m := n - 1) (r := k - 1) (by omega)
    (by omega) ht ht' (hdevsq.trans hN)
  have hm₀ : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hw := (Real.le_log_iff_exp_le
    (mul_pos (bernoulliCountMass_pos _ ht ht' _ (by omega)) (by positivity))).1 hlog
  have hρm : Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hρsq, hnCast]
    linarith
  have hfinal : Real.exp B ≤ bernoulliCountMass (n - 1) t (k - 1) *
      (2 * Real.sqrt (n : ℝ)) := by
    exact hw.trans (mul_le_mul_of_nonneg_left hρm (bernoulliCountMass_nonneg _ ht.le ht'.le _))
  have hlast := mul_le_mul_of_nonneg_right hfinal hρ₀.le
  let d := (n : ℝ) * bernoulliCountMass (n - 1) t (k - 1)
  refine ⟨d, ?_, rfl, ?_⟩
  · have he : n - 1 + 1 = n := by omega
    have H := hasDerivAt_binomialTailMass (n - 1) k (by omega) (by omega) ht ht'
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by linarith only [hnCast]
    rw [he, hn1] at H
    exact H
  · dsimp [d]
    nlinarith [congrArg (fun x : ℝ => 2 * bernoulliCountMass (n - 1) t (k - 1) * x) hρsq]

end FormalDP
end
