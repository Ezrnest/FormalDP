import FormalDP.Privacy.ZCDP
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Privacy / PrivacyLoss

Rényi bounds control exponential moments of privacy loss and fluctuations of likelihood ratios.
-/

section

/-! The pairwise chi-square term in `lem:barycentric`.
Finite second-order Renyi bounds imply all integrability used below. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

abbrev renyiOrderTwo : RenyiOrder := ⟨2, by norm_num⟩

/-- The real likelihood ratio; infinite RN values occur only on a null set. -/
def likelihoodRatio (x : X) : ℝ := (P.rnDeriv Q x).toReal

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem renyiMoment_two_of_ac (hac : P ≪ Q) :
    renyiMoment renyiOrderTwo P Q = ∫⁻ x, P.rnDeriv Q x ^ (2 : ℕ) ∂Q := by
  rw [renyiMoment_of_ac _ _ _ hac]
  simp only [ENNReal.rpow_two]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Finite order-two moments give the real likelihood ratio a square-integrable representative. -/
theorem likelihoodRatio_integrable_sq (hac : P ≪ Q)
    (hf : renyiMoment renyiOrderTwo P Q ≠ ⊤) :
    Integrable (fun x => likelihoodRatio P Q x ^ 2) Q := by
  rw [renyiMoment_two_of_ac P Q hac] at hf
  have hi := integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_rnDeriv P Q).pow_const (2 : ℕ)).aemeasurable hf
  simpa only [likelihoodRatio, ENNReal.toReal_pow] using hi

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem likelihoodRatio_memLp_two (hac : P ≪ Q)
    (hf : renyiMoment renyiOrderTwo P Q ≠ ⊤) : MemLp (likelihoodRatio P Q) 2 Q := by
  apply (memLp_two_iff_integrable_sq
    (Measure.measurable_rnDeriv P Q).ennreal_toReal.aestronglyMeasurable).mpr
  exact likelihoodRatio_integrable_sq P Q hac hf

theorem likelihoodRatio_integral (hac : P ≪ Q) : ∫ x, likelihoodRatio P Q x ∂Q = 1 := by
  simpa only [likelihoodRatio, probReal_univ] using Measure.integral_toReal_rnDeriv hac

omit [IsProbabilityMeasure Q] in
theorem likelihoodRatio_integral_sq (hac : P ≪ Q) :
    ∫ x, likelihoodRatio P Q x ^ 2 ∂Q = (renyiMoment renyiOrderTwo P Q).toReal := by
  rw [renyiMoment_two_of_ac P Q hac]
  have hi := integral_toReal ((Measure.measurable_rnDeriv P Q).pow_const (2 : ℕ)).aemeasurable
    (show ∀ᵐ x ∂Q, P.rnDeriv Q x ^ (2 : ℕ) < ⊤ from
      (Measure.rnDeriv_lt_top P Q).mono fun x hx => ENNReal.pow_lt_top hx)
  simpa only [likelihoodRatio, ENNReal.toReal_pow] using hi

/-- Exact centered second-moment identity, with its finiteness hypothesis retained. -/
theorem likelihoodRatio_chiSquare (hac : P ≪ Q)
    (hf : renyiMoment renyiOrderTwo P Q ≠ ⊤) :
    ∫ x, (likelihoodRatio P Q x - 1) ^ 2 ∂Q =
      (renyiMoment renyiOrderTwo P Q).toReal - 1 := by
  have hs := likelihoodRatio_integrable_sq P Q hac hf
  have h1 : Integrable (fun x => likelihoodRatio P Q x) Q := by
    exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv
      (μ := P) (ν := Q) (s := Set.univ) (measure_ne_top P Set.univ))
  have he : (fun x => (likelihoodRatio P Q x - 1) ^ 2) =
      fun x => likelihoodRatio P Q x ^ 2 - 2 * likelihoodRatio P Q x + 1 := by
    funext x; ring
  have hadd := integral_add (hs.sub (h1.const_mul 2)) (integrable_const (1 : ℝ))
  simp only [Pi.sub_apply] at hadd
  rw [he, hadd, integral_sub hs (h1.const_mul 2), integral_const_mul, likelihoodRatio_integral P Q hac,
    likelihoodRatio_integral_sq P Q hac]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The sharp pairwise term used before changing to a mixture reference law. -/
theorem chiSquare_le_of_renyi_two {b : ℝ}
    (hb : renyiDivergence renyiOrderTwo P Q ≤ (b : EReal)) :
    ∫ x, (likelihoodRatio P Q x - 1) ^ 2 ∂Q ≤ Real.exp b - 1 := by
  have hm := (renyiDivergence_le_iff_moment renyiOrderTwo P Q b).mp hb
  have ha := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo P Q b).mp hb).1
  have hfin : renyiMoment renyiOrderTwo P Q ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt hm ENNReal.ofReal_lt_top)
  rw [likelihoodRatio_chiSquare P Q ha hfin]
  apply sub_le_sub_right
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  simpa only [renyiOrderTwo, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_mul, ENNReal.toReal_ofReal (Real.exp_pos b).le] using ht
variable {A : Type*} [MeasurableSpace A] {n : ℕ}

/-- Every ordered adjacent pair of zCDP output laws obeys the sharp chi-square bound. -/
theorem IsZCDP.chiSquare_le (M : Mechanism A X n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (S T : Dataset A n) (hST : Adjacent S T) :
    ∫ x, (likelihoodRatio (M.kernel S) (M.kernel T) x - 1) ^ 2 ∂M.kernel T ≤
      Real.exp (2 * ρ) - 1 :=
  chiSquare_le_of_renyi_two (M.kernel S) (M.kernel T) (hM S T hST renyiOrderTwo)

end FormalDP
end

end

section

/-! Privacy-loss exponential moments for `lem:privacy-loss-moments`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The log likelihood ratio, with total values on exceptional null sets. -/
def privacyLoss (x : X) : ℝ := Real.log (likelihoodRatio P Q x)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem privacyLoss_measurable : Measurable (privacyLoss P Q) :=
  (Measure.measurable_rnDeriv P Q).ennreal_toReal.log

theorem likelihoodRatio_pos_ae (hQP : Q ≪ P) :
    ∀ᵐ x ∂Q, 0 < likelihoodRatio P Q x := by
  filter_upwards [Measure.rnDeriv_pos' hQP, Measure.rnDeriv_lt_top P Q] with x hp ht
  exact ENNReal.toReal_pos hp.ne' ht.ne

/-- Under equivalence, exponentiating any real multiple of privacy loss gives the RN power. -/
theorem privacyLoss_exp_ae (hQP : Q ≪ P) (t : ℝ) :
    (fun x => ENNReal.ofReal (Real.exp (t * privacyLoss P Q x))) =ᵐ[Q]
      fun x => P.rnDeriv Q x ^ t := by
  filter_upwards [likelihoodRatio_pos_ae P Q hQP, Measure.rnDeriv_lt_top P Q] with x hp ht
  rw [privacyLoss, mul_comm t, ← Real.rpow_def_of_pos hp,
    ← ENNReal.ofReal_rpow_of_pos hp]
  simp only [likelihoodRatio, ENNReal.ofReal_toReal ht.ne]

/-- The positive-order exponential moment is exactly the guarded Renyi moment. -/
theorem privacyLoss_lintegral_exp (hPQ : P ≪ Q) (hQP : Q ≪ P) (a : RenyiOrder) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((a : ℝ) * privacyLoss P Q x)) ∂Q =
      renyiMoment a P Q := by
  rw [renyiMoment_of_ac _ _ _ hPQ]
  exact lintegral_congr_ae (privacyLoss_exp_ae P Q hQP a)

/-- A finite Renyi upper bound controls the actual privacy-loss exponential moment. -/
theorem privacyLoss_exp_bound (hQP : Q ≪ P) (a : RenyiOrder) {b : ℝ}
    (hb : renyiDivergence a P Q ≤ (b : EReal)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((a : ℝ) * privacyLoss P Q x)) ∂Q ≤
      ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * b)) := by
  have ha := ((renyiDivergence_le_iff_ac_integral a P Q b).mp hb).1
  rw [privacyLoss_lintegral_exp P Q ha hQP a]
  exact (renyiDivergence_le_iff_moment a P Q b).mp hb

/-- The same bound ensures Bochner integrability rather than relying on its default value. -/
theorem privacyLoss_exp_integrable (hQP : Q ≪ P) (a : RenyiOrder) {b : ℝ}
    (hb : renyiDivergence a P Q ≤ (b : EReal)) :
    Integrable (fun x => Real.exp ((a : ℝ) * privacyLoss P Q x)) Q := by
  have hf := ne_of_lt (lt_of_le_of_lt (privacyLoss_exp_bound P Q hQP a hb)
    ENNReal.ofReal_lt_top)
  have hi := integrable_toReal_of_lintegral_ne_top
    (((privacyLoss_measurable P Q).const_mul (a : ℝ)).exp.ennreal_ofReal.aemeasurable) hf
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hi
variable {A : Type*} [MeasurableSpace A] {n : ℕ}

/-- zCDP controls each privacy-loss exponential moment at every order greater than one. -/
theorem IsZCDP.privacyLoss_exp_bound (M : Mechanism A X n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (S T : Dataset A n) (hST : Adjacent S T) (a : RenyiOrder) :
    ∫⁻ x, ENNReal.ofReal
      (Real.exp ((a : ℝ) * privacyLoss (M.kernel S) (M.kernel T) x)) ∂M.kernel T ≤
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * ρ)) := by
  have he := FormalDP.privacyLoss_exp_bound (M.kernel S) (M.kernel T)
    (hM.absolutelyContinuous M T S hST.symm) a (hM S T hST a)
  convert he using 1
  congr 2
  ring

end FormalDP
end

end

section

/-! Negative privacy-loss moments under the same reference law.
Dependency of `lem:privacy-loss-moments`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Swapping the laws negates privacy loss on the original numerator law. -/
theorem privacyLoss_swap_ae (hPQ : P ≪ Q) :
    privacyLoss Q P =ᵐ[P] fun x => -privacyLoss P Q x := by
  filter_upwards [Measure.inv_rnDeriv hPQ] with x hx
  simp only [Pi.inv_apply] at hx
  simp only [privacyLoss, likelihoodRatio, ← hx, ENNReal.toReal_inv, Real.log_inv]

/-- Changing measure shifts the negative exponent by one, without changing the
reference law on the left side of the identity. -/
theorem privacyLoss_lintegral_negative (hPQ : P ≪ Q) (hQP : Q ≪ P) (a : RenyiOrder) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((1 - (a : ℝ)) * privacyLoss P Q x)) ∂Q =
      renyiMoment a Q P := by
  rw [← privacyLoss_lintegral_exp Q P hQP hPQ a]
  rw [← lintegral_rnDeriv_mul hQP
    (((privacyLoss_measurable P Q).const_mul (1 - (a : ℝ))).exp.ennreal_ofReal.aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [privacyLoss_swap_ae P Q hPQ, privacyLoss_exp_ae Q P hPQ 1] with x hs hr
  simp only [one_mul, ENNReal.rpow_one] at hr
  rw [← hr, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hs]
  congr 2
  ring

/-- A reverse Renyi bound controls a negative exponential moment under Q. -/
theorem privacyLoss_negative_bound (hPQ : P ≪ Q) (a : RenyiOrder) {b : ℝ}
    (hb : renyiDivergence a Q P ≤ (b : EReal)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((1 - (a : ℝ)) * privacyLoss P Q x)) ∂Q ≤
      ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * b)) := by
  have ha := ((renyiDivergence_le_iff_ac_integral a Q P b).mp hb).1
  rw [privacyLoss_lintegral_negative P Q hPQ ha a]
  exact (renyiDivergence_le_iff_moment a Q P b).mp hb

theorem privacyLoss_negative_integrable (hPQ : P ≪ Q) (a : RenyiOrder) {b : ℝ}
    (hb : renyiDivergence a Q P ≤ (b : EReal)) :
    Integrable (fun x => Real.exp ((1 - (a : ℝ)) * privacyLoss P Q x)) Q := by
  have hf := ne_of_lt (lt_of_le_of_lt (privacyLoss_negative_bound P Q hPQ a hb)
    ENNReal.ofReal_lt_top)
  have hi := integrable_toReal_of_lintegral_ne_top
    (((privacyLoss_measurable P Q).const_mul (1 - (a : ℝ))).exp.ennreal_ofReal.aemeasurable) hf
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hi

/-- Two-sided Renyi bounds control the absolute privacy-loss exponential moment. -/
theorem privacyLoss_abs_exp_bound (a : RenyiOrder) {b : ℝ}
    (hPQ : renyiDivergence a P Q ≤ (b : EReal))
    (hQP : renyiDivergence a Q P ≤ (b : EReal)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * |privacyLoss P Q x|)) ∂Q ≤
      ENNReal.ofReal (2 * Real.exp (((a : ℝ) - 1) * b)) := by
  have ha := ((renyiDivergence_le_iff_ac_integral a P Q b).mp hPQ).1
  have hb := ((renyiDivergence_le_iff_ac_integral a Q P b).mp hQP).1
  have hp := privacyLoss_exp_bound P Q hb a hPQ
  have hn := privacyLoss_negative_bound P Q ha a hQP
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((a : ℝ) * privacyLoss P Q x)) +
        ENNReal.ofReal (Real.exp ((1 - (a : ℝ)) * privacyLoss P Q x)) ∂Q := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : 0 ≤ privacyLoss P Q x
      · rw [abs_of_nonneg hx]
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg (lt_of_not_ge hx)]
        have he : ((a : ℝ) - 1) * -privacyLoss P Q x =
            (1 - (a : ℝ)) * privacyLoss P Q x := by ring
        rw [he]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp ((a : ℝ) * privacyLoss P Q x)) ∂Q) +
        ∫⁻ x, ENNReal.ofReal (Real.exp ((1 - (a : ℝ)) * privacyLoss P Q x)) ∂Q :=
      lintegral_add_left (((privacyLoss_measurable P Q).const_mul (a : ℝ)).exp.ennreal_ofReal) _
    _ ≤ _ := by
      have he := add_le_add hp hn
      simpa only [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] using he

variable {A : Type*} [MeasurableSpace A] {n : ℕ}

theorem IsZCDP.privacyLoss_negative_bound (M : Mechanism A X n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (S T : Dataset A n) (hST : Adjacent S T) (a : RenyiOrder) :
    ∫⁻ x, ENNReal.ofReal
      (Real.exp ((1 - (a : ℝ)) * privacyLoss (M.kernel S) (M.kernel T) x)) ∂M.kernel T ≤
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * ρ)) := by
  have he := FormalDP.privacyLoss_negative_bound (M.kernel S) (M.kernel T)
    (hM.absolutelyContinuous M S T hST) a (hM T S hST.symm a)
  convert he using 1
  congr 2
  ring
end FormalDP
end

end

section

/-! Uniform absolute privacy-loss power moments for `lem:privacy-loss-moments`.
A budget-dependent exponential moment avoids a second layer-cake proof. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

/-- Scaling an elementary exponential envelope keeps the correct power of the scale. -/
theorem scaled_pow_le_exp {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (m : ℕ) :
    x ^ m ≤ d ^ m * Real.exp ((m : ℝ) / d * x) := by
  have hp : (x / d) ^ m ≤ Real.exp ((m : ℝ) * (x / d)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_nonneg hx hd.le) (by linarith [Real.add_one_le_exp (x / d)]) m
  have he : d ^ m * (x / d) ^ m = x ^ m := by
    rw [← mul_pow, mul_div_cancel₀ _ hd.ne']
  calc
    _ = d ^ m * (x / d) ^ m := he.symm
    _ ≤ d ^ m * Real.exp ((m : ℝ) * (x / d)) := mul_le_mul_of_nonneg_left hp (pow_nonneg hd.le m)
    _ = _ := by congr 2; ring

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A reusable exponential envelope at the square-root budget scale. -/
theorem privacyLoss_scaled_exp_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (k : ℝ) (hk : 0 < k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (k / Real.sqrt ρ * |privacyLoss P Q x|)) ∂Q ≤
      ENNReal.ofReal (2 * Real.exp (k^2 + k)) := by
  have hd : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hd1 : Real.sqrt ρ ≤ 1 := (Real.sqrt_le_one).mpr hρ1
  let a : RenyiOrder := ⟨k / Real.sqrt ρ + 1, by
    have : 0 < k / Real.sqrt ρ := div_pos hk hd
    linarith⟩
  have he := privacyLoss_abs_exp_bound P Q a (hPQ a) (hQP a)
  have hexp : ((a : ℝ) - 1) * ((a : ℝ) * ρ) ≤ k^2 + k := by
    have heq : ((a : ℝ) - 1) * ((a : ℝ) * ρ) = k^2 + k * Real.sqrt ρ := by
      dsimp [a]
      have hsq := Real.sq_sqrt hρ.le
      field_simp
      nlinarith [hsq]
    rw [heq]
    nlinarith
  have he' := he.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num : (0 : ℝ) ≤ 2)))
  simpa only [a, add_sub_cancel_right] using he'

/-- Explicit uniform small-budget moment bound for every positive integer power. -/
theorem privacyLoss_power_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ x, ENNReal.ofReal (|privacyLoss P Q x| ^ m) ∂Q ≤
      ENNReal.ofReal (2 * Real.exp ((m : ℝ)^2 + m) * Real.sqrt ρ ^ m) := by
  have hd : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hb := privacyLoss_scaled_exp_bound P Q hρ hρ1 hPQ hQP (m : ℝ) hmpos
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt ρ ^ m) * ENNReal.ofReal
        (Real.exp ((m : ℝ) / Real.sqrt ρ * |privacyLoss P Q x|)) ∂Q := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (pow_nonneg hd.le m)]
      exact ENNReal.ofReal_le_ofReal (scaled_pow_le_exp (abs_nonneg _) hd m)
    _ = ENNReal.ofReal (Real.sqrt ρ ^ m) * (∫⁻ x, ENNReal.ofReal
        (Real.exp ((m : ℝ) / Real.sqrt ρ * |privacyLoss P Q x|)) ∂Q) :=
      lintegral_const_mul _ (by
        simpa only [Real.norm_eq_abs] using
          (((privacyLoss_measurable P Q).norm.const_mul ((m : ℝ) / Real.sqrt ρ)).exp.ennreal_ofReal))
    _ ≤ _ := by
      rw [mul_comm (2 * _), ENNReal.ofReal_mul (pow_nonneg hd.le m)]
      exact mul_le_mul_right hb _
/-- The finite nonnegative moment bound gives genuine integrability of each power. -/
theorem privacyLoss_power_integrable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) : Integrable (fun x => |privacyLoss P Q x| ^ m) Q := by
  have hf := ne_of_lt (lt_of_le_of_lt (privacyLoss_power_bound P Q hρ hρ1 hPQ hQP m hm)
    ENNReal.ofReal_lt_top)
  have hmeas : Measurable (fun x => ENNReal.ofReal (|privacyLoss P Q x| ^ m)) := by
    simpa only [Real.norm_eq_abs] using
      ((privacyLoss_measurable P Q).norm.pow_const m).ennreal_ofReal
  have hi := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hf
  simpa only [ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) m)] using hi

/-- Uniform real-valued absolute moments with an explicit constant depending only on m. -/
theorem privacyLoss_integral_power_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, |privacyLoss P Q x| ^ m ∂Q ≤
      2 * Real.exp ((m : ℝ)^2 + m) * Real.sqrt ρ ^ m := by
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (privacyLoss_power_bound P Q hρ hρ1 hPQ hQP m hm)
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (|privacyLoss P Q x| ^ m)) Q := by
    simpa only [Real.norm_eq_abs] using
      ((privacyLoss_measurable P Q).norm.pow_const m).ennreal_ofReal.aemeasurable
  have hi := integral_toReal hmeas (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
  simp only [ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) m)] at hi
  rw [← hi] at hb
  simpa only [ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 * Real.exp ((m : ℝ)^2 + m) * Real.sqrt ρ ^ m)] using hb

/-- The manuscript's rho^(m/2) rate, uniform over every pair satisfying the bounds. -/
theorem privacyLoss_integral_power_rate {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, |privacyLoss P Q x| ^ m ∂Q ≤
      2 * Real.exp ((m : ℝ)^2 + m) * ρ ^ ((m : ℝ) / 2) := by
  have he := privacyLoss_integral_power_le P Q hρ hρ1 hPQ hQP m hm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hρ.le] at he
  simpa only [one_div_mul_eq_div] using he

variable {A : Type*} [MeasurableSpace A] {n : ℕ}

theorem IsZCDP.privacyLoss_power_rate (M : Mechanism A X n) {ρ : ℝ}
    (hM : IsZCDP M ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (S T : Dataset A n) (hST : Adjacent S T) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, |privacyLoss (M.kernel S) (M.kernel T) x| ^ m ∂M.kernel T ≤
      2 * Real.exp ((m : ℝ)^2 + m) * ρ ^ ((m : ℝ) / 2) :=
  privacyLoss_integral_power_rate (M.kernel S) (M.kernel T) hρ hρ1
    (hM S T hST) (hM T S hST.symm) m hm

end FormalDP
end

end

section

/-! Uniform privacy-loss tails for `lem:privacy-loss-moments`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Exponential Markov inequality in a form that avoids extended-real division. -/
theorem exponential_tail_bound {f : X → ℝ} (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (r : ℝ) {c : ℝ}
    (hm : ∫⁻ x, ENNReal.ofReal (Real.exp (s * f x)) ∂μ ≤ ENNReal.ofReal c) :
    μ {x | r ≤ f x} ≤ ENNReal.ofReal (Real.exp (-s * r) * c) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (s * (f x - r))) ∂μ := by
      apply meas_le_lintegral₀ ((hf.sub_const r).const_mul s).exp.ennreal_ofReal.aemeasurable
      intro x hx
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hs (sub_nonneg.mpr hx)))
    _ = ENNReal.ofReal (Real.exp (-s * r)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * f x)) ∂μ := by
      have he : (fun x => ENNReal.ofReal (Real.exp (s * (f x - r)))) =
          fun x => ENNReal.ofReal (Real.exp (-s * r)) *
            ENNReal.ofReal (Real.exp (s * f x)) := by
        funext x
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      rw [he, lintegral_const_mul _ (hf.const_mul s).exp.ennreal_ofReal]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right hm _

variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A two-sided order-alpha bound yields a same-reference two-sided tail bound. -/
theorem privacyLoss_tail_order (a : RenyiOrder) {b : ℝ}
    (hPQ : renyiDivergence a P Q ≤ (b : EReal))
    (hQP : renyiDivergence a Q P ≤ (b : EReal)) (r : ℝ) :
    Q {x | r ≤ |privacyLoss P Q x|} ≤
      ENNReal.ofReal (2 * Real.exp (((a : ℝ) - 1) * b - ((a : ℝ) - 1) * r)) := by
  have he := exponential_tail_bound (show Measurable (fun x => |privacyLoss P Q x|) from
      by simpa only [Real.norm_eq_abs] using (privacyLoss_measurable P Q).norm)
    (sub_pos.mpr a.property).le r
    (privacyLoss_abs_exp_bound P Q a hPQ hQP)
  have halg : Real.exp (-((a : ℝ) - 1) * r) * (2 * Real.exp (((a : ℝ) - 1) * b)) =
      2 * Real.exp (((a : ℝ) - 1) * b - ((a : ℝ) - 1) * r) := by
    rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  exact he.trans_eq (congrArg ENNReal.ofReal halg)

/-- Uniform Gaussian tail beyond twice the privacy budget. Constants are independent
of the pair of laws and retain an explicit positive-budget condition. -/
theorem privacyLoss_tail_gaussian {ρ : ℝ} (hρ : 0 < ρ)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    {r : ℝ} (hr : 2 * ρ ≤ r) :
    Q {x | r ≤ |privacyLoss P Q x|} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (16 * ρ))) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let a : RenyiOrder := ⟨r / (4 * ρ) + 1, by
    have ht : 0 < r / (4 * ρ) := by positivity
    linarith⟩
  apply (privacyLoss_tail_order P Q a (hPQ a) (hQP a) r).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  dsimp [a]
  have he : (r / (4 * ρ) + 1 - 1) * ((r / (4 * ρ) + 1) * ρ) -
      (r / (4 * ρ) + 1 - 1) * r + r ^ 2 / (16 * ρ) =
      r * (2 * ρ - r) / (8 * ρ) := by field_simp [hρ.ne']; ring
  have hn : r * (2 * ρ - r) / (8 * ρ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hrpos.le (sub_nonpos.mpr hr))
      (by positivity)
  rw [← he] at hn
  rw [neg_div]
  linarith
variable {A : Type*} [MeasurableSpace A] {n : ℕ}

/-- Uniform two-sided privacy-loss tail for each ordered adjacent zCDP output pair. -/
theorem IsZCDP.privacyLoss_tail_gaussian (M : Mechanism A X n) {ρ : ℝ}
    (hM : IsZCDP M ρ) (hρ : 0 < ρ) (S T : Dataset A n) (hST : Adjacent S T)
    {r : ℝ} (hr : 2 * ρ ≤ r) :
    M.kernel T {x | r ≤ |privacyLoss (M.kernel S) (M.kernel T) x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (16 * ρ))) :=
  FormalDP.privacyLoss_tail_gaussian (M.kernel S) (M.kernel T) hρ
    (hM S T hST) (hM T S hST.symm) hr

end FormalDP
end

end

section

/-! The second moment family in `lem:privacy-loss-moments`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

/-- A scaled exponential envelope for all powers of an exponential increment. -/
theorem scaled_exp_sub_one_pow_le {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (hd1 : d ≤ 1) (m : ℕ) :
    (Real.exp x - 1)^m ≤ d^m * Real.exp ((2 * (m : ℝ)) / d * x) := by
  have hbase : Real.exp x - 1 ≤ x * Real.exp x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    rw [he] at h
    nlinarith
  have hmd : (m : ℝ) ≤ (m : ℝ) / d := (le_div_iff₀ hd).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg m) hd1)
  calc
    _ ≤ (x * Real.exp x)^m := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp hx)) hbase m
    _ = x^m * Real.exp ((m : ℝ) * x) := by rw [mul_pow, Real.exp_nat_mul]
    _ ≤ (d^m * Real.exp ((m : ℝ) / d * x)) * Real.exp ((m : ℝ) * x) :=
      mul_le_mul_of_nonneg_right (scaled_pow_le_exp hx hd m) (Real.exp_pos _).le
    _ = d^m * Real.exp (((m : ℝ) / d + m) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right hmd hx
      rw [mul_div_assoc]
      nlinarith)) (pow_nonneg hd.le m)

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem privacyLoss_exp_power_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ x, ENNReal.ofReal ((Real.exp (|privacyLoss P Q x|) - 1)^m) ∂Q ≤
      ENNReal.ofReal (2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * Real.sqrt ρ ^ m) := by
  have hd : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hb := privacyLoss_scaled_exp_bound P Q hρ hρ1 hPQ hQP (2 * m) (by positivity)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt ρ ^ m) * ENNReal.ofReal
        (Real.exp ((2 * (m : ℝ)) / Real.sqrt ρ * |privacyLoss P Q x|)) ∂Q := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (pow_nonneg hd.le m)]
      exact ENNReal.ofReal_le_ofReal
        (scaled_exp_sub_one_pow_le (abs_nonneg _) hd (Real.sqrt_le_one.mpr hρ1) m)
    _ = ENNReal.ofReal (Real.sqrt ρ ^ m) * (∫⁻ x, ENNReal.ofReal
        (Real.exp ((2 * (m : ℝ)) / Real.sqrt ρ * |privacyLoss P Q x|)) ∂Q) :=
      lintegral_const_mul _ (by
        simpa only [Real.norm_eq_abs] using
          (((privacyLoss_measurable P Q).norm.const_mul ((2 * (m : ℝ)) / Real.sqrt ρ)).exp.ennreal_ofReal))
    _ ≤ _ := by
      rw [mul_comm (2 * _), ENNReal.ofReal_mul (pow_nonneg hd.le m)]
      exact mul_le_mul_right hb _
/-- The finite nonnegative moment bound gives genuine integrability of each exponential-increment power. -/
theorem privacyLoss_exp_power_integrable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) : Integrable (fun x => (Real.exp (|privacyLoss P Q x|) - 1)^m) Q := by
  have hf := ne_of_lt (lt_of_le_of_lt (privacyLoss_exp_power_bound P Q hρ hρ1 hPQ hQP m hm)
    ENNReal.ofReal_lt_top)
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Real.exp (|privacyLoss P Q x|) - 1)^m)) := by
    simpa only [Real.norm_eq_abs] using
      (((privacyLoss_measurable P Q).norm.exp.sub_const 1).pow_const m).ennreal_ofReal
  have hi := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hf
  simpa only [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) m)] using hi

/-- Uniform real-valued exponential-increment moments with an explicit constant depending only on m. -/
theorem privacyLoss_integral_exp_power_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, (Real.exp (|privacyLoss P Q x|) - 1)^m ∂Q ≤
      2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * Real.sqrt ρ ^ m := by
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (privacyLoss_exp_power_bound P Q hρ hρ1 hPQ hQP m hm)
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal ((Real.exp (|privacyLoss P Q x|) - 1)^m)) Q := by
    simpa only [Real.norm_eq_abs] using
      (((privacyLoss_measurable P Q).norm.exp.sub_const 1).pow_const m).ennreal_ofReal.aemeasurable
  have hi := integral_toReal hmeas (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
  simp only [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) m)] at hi
  rw [← hi] at hb
  simpa only [ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * Real.sqrt ρ ^ m)] using hb

/-- The manuscript's rho^(m/2) rate, uniform over every pair satisfying the bounds. -/
theorem privacyLoss_integral_exp_power_rate {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, (Real.exp (|privacyLoss P Q x|) - 1)^m ∂Q ≤
      2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) := by
  have he := privacyLoss_integral_exp_power_le P Q hρ hρ1 hPQ hQP m hm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hρ.le] at he
  simpa only [one_div_mul_eq_div] using he

variable {A : Type*} [MeasurableSpace A] {n : ℕ}

theorem IsZCDP.privacyLoss_exp_power_rate (M : Mechanism A X n) {ρ : ℝ}
    (hM : IsZCDP M ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (S T : Dataset A n) (hST : Adjacent S T) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x, (Real.exp (|privacyLoss (M.kernel S) (M.kernel T) x|) - 1)^m ∂M.kernel T ≤
      2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) :=
  privacyLoss_integral_exp_power_rate (M.kernel S) (M.kernel T) hρ hρ1
    (hM S T hST) (hM T S hST.symm) m hm

end FormalDP
end

end

section

/-! Likelihood-ratio difference moments for `lem:barycentric`. -/
noncomputable section
open MeasureTheory
namespace FormalDP

/-- An exponential difference is bounded by the exponential increment of absolute value. -/
theorem abs_exp_sub_one_le_exp_abs (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  apply abs_le.mpr
  constructor
  · have h := Real.exp_le_exp.mpr (neg_le_abs x)
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    linarith
  · exact sub_le_sub_right (Real.exp_le_exp.mpr (le_abs_self x)) 1

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The privacy-loss moments control every absolute likelihood-ratio difference moment. -/
theorem likelihoodRatio_difference_power {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x => |likelihoodRatio P Q x - 1|^m) Q ∧
      (∫ x, |likelihoodRatio P Q x - 1|^m ∂Q) ≤
        2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) := by
  have hac : Q ≪ P := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo Q P (2 * ρ)).mp
    (hQP renyiOrderTwo)).1
  have hb : ∀ᵐ x ∂Q, |likelihoodRatio P Q x - 1|^m ≤ (Real.exp |privacyLoss P Q x| - 1)^m := by
    filter_upwards [likelihoodRatio_pos_ae P Q hac] with x hx
    have he : Real.exp (privacyLoss P Q x) = likelihoodRatio P Q x := Real.exp_log hx
    rw [← he]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le_exp_abs _) m
  have hg := privacyLoss_exp_power_integrable P Q hρ hρ1 hPQ hQP m hm
  have hi : Integrable (fun x => |likelihoodRatio P Q x - 1|^m) Q := by
    apply hg.mono'
      (show AEStronglyMeasurable (fun x => |likelihoodRatio P Q x - 1|^m) Q from by
        simpa only [Real.norm_eq_abs, likelihoodRatio] using
          ((((Measure.measurable_rnDeriv P Q).ennreal_toReal.sub_const 1).norm.pow_const m).aestronglyMeasurable))
    filter_upwards [hb] with x hx
    have hn : 0 ≤ |likelihoodRatio P Q x - 1|^m := pow_nonneg (abs_nonneg _) m
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hx
  exact ⟨hi, (integral_mono_ae hi hg hb).trans
    (privacyLoss_integral_exp_power_rate P Q hρ hρ1 hPQ hQP m hm)⟩

/-- The fourth moment input needed by the denominator-error Cauchy--Schwarz bound. -/
theorem likelihoodRatio_difference_fourth {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ)) :
    Integrable (fun x => |likelihoodRatio P Q x - 1|^4) Q ∧
      (∫ x, |likelihoodRatio P Q x - 1|^4 ∂Q) ≤ 2 * Real.exp 72 * ρ^2 := by
  have he := likelihoodRatio_difference_power P Q hρ hρ1 hPQ hQP 4 (by norm_num)
  norm_num at he
  exact he

/-- The squared likelihood difference is an L² function, with no unproved moment assumption. -/
theorem likelihoodRatio_difference_sq_memLp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ a : RenyiOrder, renyiDivergence a Q P ≤ ((a : ℝ) * ρ : ℝ)) :
    MemLp (fun x => (likelihoodRatio P Q x - 1)^2) 2 Q := by
  apply (memLp_two_iff_integrable_sq
    (((Measure.measurable_rnDeriv P Q).ennreal_toReal.sub_const 1).pow_const 2).aestronglyMeasurable).mpr
  change Integrable (fun x => ((likelihoodRatio P Q x - 1)^2)^2) Q
  have he : (fun x => ((likelihoodRatio P Q x - 1)^2)^2) =
      (fun x => |likelihoodRatio P Q x - 1|^4) := by
    funext x
    simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  rw [he]
  exact (likelihoodRatio_difference_fourth P Q hρ hρ1 hPQ hQP).1
end FormalDP
end

end
