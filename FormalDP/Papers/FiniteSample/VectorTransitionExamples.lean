import FormalDP.Papers.FiniteSample.VectorTransitionLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit parameter sequences for the vector minimax transition. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem eventually_log_natCast_le_rpow {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ p := by
  have h := (isLittleO_log_rpow_atTop hp).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] using hn)

private theorem transitionExample_privacyRange {n : ℕ} (hn : 1 ≤ (n : ℝ)) {ε δ p : ℝ}
    (hp : 0 < p) (hεa : Real.exp ε - 1 = (n : ℝ) ^ (-p)) (hδ : 0 < δ)
    (hδa : δ < Real.exp ε - 1) :
    0 ≤ ε ∧ ε ≤ 1 ∧ δ < 1 ∧ 0 < vectorMeanPrivacyScale n ε δ := by
  have hx : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have ha : 0 < Real.exp ε - 1 := hδ.trans hδa
  have ha₁ : Real.exp ε - 1 ≤ 1 := hεa.symm ▸
    Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hp.le)
  refine ⟨(Real.one_lt_exp_iff.mp (by linarith)).le, ?_, hδa.trans_le ha₁, ?_⟩
  · exact Real.exp_le_exp.mp (by linarith [Real.add_one_le_exp (1 : ℝ)])
  · exact mul_pos hx (add_pos ha hδ)

private theorem transitionExample_profile
    {d n : ℕ} {ε δ r c C : ℝ} (hδ : 0 < δ)
    (hr : 0 ≤ r) (hc₁ : c ≤ 1) (hrd : r ≤ d) (hsample : (d : ℝ)/n ≤ r)
    (hnoise : c*r ≤ (d : ℝ)^2*vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)
    (hsub : c*r ≤ (d : ℝ)/((n : ℝ)*δ))
    (hupper : min ((d : ℝ)^2*vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)
      ((d : ℝ)/((n : ℝ)*δ)) ≤ C*r) :
    c*r ≤ (d : ℝ)*vectorTransitionRate d n ε δ ∧
      (d : ℝ)*vectorTransitionRate d n ε δ ≤ (1+C)*r := by
  have he : (d : ℝ)*vectorTransitionRate d n ε δ =
      min (d : ℝ) ((d : ℝ)/n + min
        ((d : ℝ)^2*vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)
        ((d : ℝ)/((n : ℝ)*δ))) := by
    rw [vectorTransitionRate]
    simp only [ite_eq_right hδ.ne']
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg d), mul_one, mul_add,
      mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
    congr 2 <;> ring_nf
  rw [he]
  exact ⟨le_min ((mul_le_of_le_one_left hr hc₁).trans hrd)
    ((le_min hnoise hsub).trans (le_add_of_nonneg_left (by positivity))),
    (min_le_right _ _).trans (by linarith only [hsample,hupper])⟩

private theorem transitionExample_sameDimension
    {n : ℕ} {ε δ Y aJ bJ : ℝ} (hn : 1 ≤ (n : ℝ))
    (hεa : Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ)) (hδ : 0 < δ)
    (hδa : δ ≤ Real.exp ε - 1) (hlog : 1 ≤ Real.log (n : ℝ))
    (hlogX : Real.log (n : ℝ) ≤ (n : ℝ)^(1/3 : ℝ))
    (haJ : 0 < aJ)
    (hJlo : aJ * Real.log (n : ℝ) ≤ vectorMeanPrivacyLog n ε δ)
    (hJhi : vectorMeanPrivacyLog n ε δ ≤ bJ * Real.log (n : ℝ))
    (hY : 1 ≤ Y)
    (hsub : δ⁻¹ = (n : ℝ)^(2/3 : ℝ)*Y) :
    let B := (n : ℝ)^(2/3 : ℝ) * min (Real.log (n : ℝ)) Y
    min (aJ/4) 1 * B ≤ (n : ℝ)*vectorTransitionRate n n ε δ ∧
      (n : ℝ)*vectorTransitionRate n n ε δ ≤ (1 + max bJ 1) * B := by
  dsimp only
  let x : ℝ := n
  let l := Real.log x
  let T := x^(2/3 : ℝ)
  let Λ := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog n ε δ
  let C := max bJ 1
  let c := min (aJ/4) 1
  let B := T * min l Y
  have hx : 0 < x := zero_lt_one.trans_le hn
  have hT : 0 < T := Real.rpow_pos_of_pos hx _
  have hT₁ : 1 ≤ T := Real.one_le_rpow hn (by norm_num)
  have hA : x * (Real.exp ε - 1) = T := by
    nth_rw 1 [← Real.rpow_one x]
    rw [hεa, ← Real.rpow_add hx]
    norm_num [T]
  have hΛlo : T ≤ Λ := by
    unfold Λ vectorMeanPrivacyScale
    change T ≤ x * (Real.exp ε - 1 + δ)
    rw [mul_add, hA]
    exact le_add_of_nonneg_right (mul_nonneg hx.le hδ.le)
  have hΛhi : Λ ≤ 2*T := by
    unfold Λ vectorMeanPrivacyScale
    change x*(Real.exp ε - 1 + δ) ≤ 2*T
    rw [mul_add, hA]
    linarith [mul_le_mul_of_nonneg_left hδa hx.le]
  have hΛ : 0 < Λ := hT.trans_le hΛlo
  have hpow : x^2 / T^2 = T := by
    unfold T
    rw [← Real.rpow_natCast x, ← Real.rpow_natCast (x ^ (2/3 : ℝ)),
      ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    norm_num
  have hJ₀ : 0 ≤ J := (mul_nonneg haJ.le (zero_le_one.trans hlog)).trans hJlo
  have hN : 0 ≤ x^2*J := mul_nonneg (sq_nonneg _) hJ₀
  have hNlo : (aJ/4)*(T*l) ≤ x^2*J/Λ^2 := calc
    _ ≤ T*J/4 := by
      have := mul_le_mul_of_nonneg_left hJlo (div_nonneg hT.le (by norm_num : (0:ℝ) ≤ 4))
      nlinarith only [this]
    _ = (x^2/T^2)*J/4 := by rw [hpow]
    _ = x^2*J/(2*T)^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hN (sq_pos_of_pos hΛ)
      (pow_le_pow_left₀ hΛ.le hΛhi 2)
  have hNhi : x^2*J/Λ^2 ≤ bJ*(T*l) := calc
    _ ≤ x^2*J/T^2 := div_le_div_of_nonneg_left hN (sq_pos_of_pos hT)
      (pow_le_pow_left₀ hT.le hΛlo 2)
    _ = (x^2/T^2)*J := by ring
    _ = T*J := by rw [hpow]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hJhi hT.le
      nlinarith only [this]
  have hB₀ : 0 ≤ B := mul_nonneg hT.le (le_min (zero_le_one.trans hlog) (zero_le_one.trans hY))
  have hBx : B ≤ x := calc
    B ≤ T*l := mul_le_mul_of_nonneg_left (min_le_left _ _) hT.le
    _ ≤ T*x^(1/3 : ℝ) := mul_le_mul_of_nonneg_left hlogX hT.le
    _ = x := by unfold T; rw [← Real.rpow_add hx]; norm_num
  have hB₁ : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le hT₁ (le_min hlog hY)
  have hs' : x/(x*δ) = T*Y := by
    rw [div_mul_eq_div_div, div_self hx.ne', one_div, hsub]
  have hc : 0 ≤ c := le_min (by positivity) zero_le_one
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hNlo' : c*B ≤ x^2*J/Λ^2 :=
    (mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_left _ _) hT.le)
      hB₀ (by positivity)).trans hNlo
  have hSlo : c*B ≤ x/(x*δ) := by
    rw [hs']
    exact (mul_le_of_le_one_left hB₀ (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le)
  have hSwitch : min (x^2*J/Λ^2) (x/(x*δ)) ≤ C*B := by
    unfold B
    rw [hs', mul_min_of_nonneg _ _ hT.le, mul_min_of_nonneg _ _ hC]
    apply min_le_min
    · exact hNhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  change c*B ≤ x*vectorTransitionRate n n ε δ ∧ x*vectorTransitionRate n n ε δ ≤ (1+C)*B
  exact transitionExample_profile hδ (c := c) (C := C) hB₀ (min_le_right _ _) hBx
    (by rw [div_self hx.ne']; exact hB₁) hNlo' hSlo hSwitch

private theorem transitionExample_logBudget_data {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
      δ = (n : ℝ)^(-(2/3) : ℝ) * Real.log (n : ℝ)^(-β) →
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < Real.exp ε - 1 ∧ δ < 1 ∧
      0 < vectorMeanPrivacyScale n ε δ ∧
      relativeGaussianLog ε δ ≤ (2+β)*Real.log (n : ℝ) ∧
      δ⁻¹ = (n : ℝ)^(2/3 : ℝ) * Real.log (n : ℝ)^β ∧
      let B := (n : ℝ)^(2/3 : ℝ) * Real.log (n : ℝ)^(min β 1)
      (1/12)*B ≤ (n : ℝ)*vectorTransitionRate n n ε δ ∧
        (n : ℝ)*vectorTransitionRate n n ε δ ≤ (3+β)*B := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually (eventually_gt_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_log_natCast_le_rpow (show (0 : ℝ) < 1/3 by norm_num)] with n hx hl hlX
  let x : ℝ := n
  let l := Real.log x
  change 1 ≤ l at hl
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  refine ⟨by exact_mod_cast (show 0 < (n : ℝ) from hx₀), ?_⟩
  intro ε δ hεa hδeq
  have hδ : 0 < δ := hδeq.symm ▸ mul_pos (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_pos_of_pos hl₀ _)
  have hδa : δ < Real.exp ε - 1 := by
    rw [hδeq, hεa]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hx₀.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hβ))).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num))
  obtain ⟨hε,hε₁,hδ₁,hΛ⟩ := transitionExample_privacyRange hx.le (by norm_num) hεa hδ hδa
  have hlogeq : Real.log ((Real.exp ε - 1) / δ) = l/3+β*Real.log l := by
    rw [hεa,hδeq, Real.log_div (Real.rpow_pos_of_pos hx₀ _).ne'
      (mul_pos (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_pos_of_pos hl₀ _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hx₀ _).ne' (Real.rpow_pos_of_pos hl₀ _).ne',
      Real.log_rpow hx₀, Real.log_rpow hx₀, Real.log_rpow hl₀]
    change _ * l - (_ * l + _ * Real.log l) = _
    ring
  have hℓl := Real.log_nonneg hl
  have hJ : vectorMeanPrivacyLog n ε δ = min x (1 + (l/3+β*Real.log l)) := by
    simp only [vectorMeanPrivacyLog, ite_eq_right hδ.ne', relativeGaussianLog, hlogeq]
    rw [max_eq_right (show 0 ≤ l/3 + β*Real.log l by positivity)]
  have hlx : l ≤ x := by
    exact (Real.log_le_sub_one_of_pos hx₀).trans (by linarith)
  have hJlo : (1/3)*l ≤ vectorMeanPrivacyLog n ε δ := by
    rw [hJ]
    exact le_min (by linarith) (by linarith [mul_nonneg hβ hℓl])
  have hJraw : relativeGaussianLog ε δ ≤ (2+β)*l := by
    unfold relativeGaussianLog
    rw [hlogeq,max_eq_right (show 0 ≤ l/3+β*Real.log l by positivity)]
    have hh : Real.log l ≤ l := (Real.log_le_sub_one_of_pos hl₀).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hh hβ]
  have hJhi : vectorMeanPrivacyLog n ε δ ≤ (2+β)*l := by
    rw [vectorMeanPrivacyLog, ite_eq_right hδ.ne']
    exact (min_le_right _ _).trans hJraw
  have hsub : δ⁻¹ = x^(2/3 : ℝ)*l^β := by
    rw [hδeq, Real.rpow_neg hx₀.le, Real.rpow_neg hl₀.le, mul_inv, inv_inv, inv_inv]
  refine ⟨hε,hε₁,hδ,hδa,hδ₁,hΛ,hJraw,hsub,?_⟩
  have hmin : min l (l^β) = l^(min β 1) := by
    rcases le_total β 1 with h | h
    · rw [min_eq_left h, min_eq_right (show l^β ≤ l by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl h)]
    · rw [min_eq_right h, Real.rpow_one, min_eq_left (show l ≤ l^β by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl h)]
  have hc := transitionExample_sameDimension hx.le hεa hδ hδa.le hl hlX
    (aJ := 1/3) (bJ := 2+β) (by norm_num) hJlo hJhi (Real.one_le_rpow hl hβ) hsub
  dsimp only at hc ⊢
  rw [hmin, min_eq_left (by norm_num : (1/3 : ℝ)/4 ≤ 1),
    max_eq_left (by linarith : (1 : ℝ) ≤ 2+β)] at hc
  rw [show (1/3 : ℝ)/4 = 1/12 by norm_num, show 1+(2+β) = 3+β by ring] at hc
  exact hc

private theorem transitionExample_transfer {d n : ℕ} {ε δ k c C B : ℝ}
    (hd : 0 < d) (hk : 0 ≤ k)
    (hlo : c*B ≤ (d : ℝ)*vectorTransitionRate d n ε δ)
    (hhi : (d : ℝ)*vectorTransitionRate d n ε δ ≤ C*B)
    (hrate : let t := vectorTransitionRate d n ε δ
      (ENNReal.ofReal (k * (d : ℝ) * t) ≤ vectorSignMinimaxRisk d n ε δ ∧
        vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * t)) ∧
      (ENNReal.ofReal (k * (d : ℝ) * t) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * t)) ∧
      (ENNReal.ofReal (k * t) ≤ vectorBallMinimaxRisk d n ε δ ∧
        vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * t))) :
    (ENNReal.ofReal ((k*c)*B) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal ((2048*C)*B)) ∧
    (ENNReal.ofReal ((k*c)*B) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal ((2048*C)*B)) ∧
    (ENNReal.ofReal ((k*c)*(B/d)) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal ((2048*C)*(B/d))) := by
  let t := vectorTransitionRate d n ε δ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hs,hc,hb⟩ := hrate
  have hslo : ENNReal.ofReal ((k*c)*B) ≤ ENNReal.ofReal (k*d*t) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hk
  have hshi : ENNReal.ofReal (2048*d*t) ≤ ENNReal.ofReal ((2048*C)*B) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2048)
  have hblo : ENNReal.ofReal ((k*c)*(B/d)) ≤ ENNReal.ofReal (k*t) := by
    apply ENNReal.ofReal_le_ofReal
    have h := (div_le_iff₀ hd').2 (show c*B ≤ t*d by simpa only [mul_comm t] using hlo)
    exact (show (k*c)*(B/d) = k*(c*B/d) by ring).le.trans (mul_le_mul_of_nonneg_left h hk)
  have hbhi : ENNReal.ofReal (2048*t) ≤ ENNReal.ofReal ((2048*C)*(B/d)) := by
    apply ENNReal.ofReal_le_ofReal
    have h := (le_div_iff₀ hd').2 (show t*d ≤ C*B by simpa only [mul_comm t] using hhi)
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2048)).trans
      (show 2048*(C*B/d) = (2048*C)*(B/d) by ring).le
  exact ⟨⟨hslo.trans hs.1, hs.2.trans hshi⟩, ⟨hslo.trans hc.1,hc.2.trans hshi⟩,
    ⟨hblo.trans hb.1,hb.2.trans hbhi⟩⟩

/-- For the logarithmic allowance family,
the cube risks have order N^(2/3)(log N)^min(β,1), and the ball risk is divided by N. -/
theorem vectorMinimaxRisk_transition_logBudget (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
      δ = (n : ℝ)^(-(2/3) : ℝ) * Real.log (n : ℝ)^(-β) →
      let B := (n : ℝ)^(2/3 : ℝ) * Real.log (n : ℝ)^(min β 1)
      (ENNReal.ofReal (c*B) ≤ vectorSignMinimaxRisk n n ε δ ∧
        vectorSignMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*B)) ∧
      (ENNReal.ofReal (c*B) ≤ vectorCubeMinimaxRisk n n ε δ ∧
        vectorCubeMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*B)) ∧
      (ENNReal.ofReal (c*(B/n)) ≤ vectorBallMinimaxRisk n n ε δ ∧
        vectorBallMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*(B/n))) := by
  obtain ⟨k,hk,hrate⟩ := vectorMinimaxRisk_transition_rate
  refine ⟨k/12,by positivity,2048*(3+β),by positivity,?_⟩
  filter_upwards [transitionExample_logBudget_data hβ] with n h ε δ hεa hδeq
  obtain ⟨hn,h₀⟩ := h
  obtain ⟨hε,hε₁,hδ,_,hδ₁,hΛ,_,_,hlo,hhi⟩ := h₀ hεa hδeq
  have h := transitionExample_transfer hn hk.le hlo hhi
    ((hrate n n hn hn ε δ hε hε₁ hδ.le hδ₁).2.2 hΛ)
  rw [show k*(1/12) = k/12 by ring] at h
  exact h


private theorem transitionExample_polynomialBudget_data {γ : ℝ} (hγ : 2/3 < γ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
      δ = (n : ℝ)^(-γ) →
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < vectorMeanPrivacyScale n ε δ ∧
      let B := (n : ℝ)^(2/3 : ℝ)*Real.log (n : ℝ)
      min (min (γ-1/3) 1/4) 1 * B ≤ (n : ℝ)*vectorTransitionRate n n ε δ ∧
        (n : ℝ)*vectorTransitionRate n n ε δ ≤ (γ+2)*B := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hη : 0 < γ-2/3 := sub_pos.mpr hγ
  filter_upwards [hN.eventually (eventually_gt_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_log_natCast_le_rpow (show (0 : ℝ) < 1/3 by norm_num),
    eventually_log_natCast_le_rpow hη] with n hx hl hlX hlY
  let x : ℝ := n
  let l := Real.log x
  let aJ := min (γ-1/3) 1
  change 1 ≤ l at hl
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hcoef : 0 < γ-1/3 := by linarith
  have haJ : 0 < aJ := lt_min hcoef zero_lt_one
  refine ⟨by exact_mod_cast (show 0 < (n : ℝ) from hx₀), ?_⟩
  intro ε δ hεa hδeq
  have hδ : 0 < δ := hδeq.symm ▸ Real.rpow_pos_of_pos hx₀ _
  have hδa : δ < Real.exp ε - 1 := by
    rw [hδeq, hεa]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  obtain ⟨hε,hε₁,hδ₁,hΛ⟩ := transitionExample_privacyRange hx.le (by norm_num) hεa hδ hδa
  refine ⟨hε,hε₁,hδ,hδ₁,hΛ,?_⟩
  have hlogeq : Real.log ((Real.exp ε - 1)/δ) = (γ-1/3)*l := by
    rw [hεa,hδeq,Real.log_div (Real.rpow_pos_of_pos hx₀ _).ne' (Real.rpow_pos_of_pos hx₀ _).ne',
      Real.log_rpow hx₀,Real.log_rpow hx₀]
    change _ * l - _ * l = _
    ring
  have hJ : vectorMeanPrivacyLog n ε δ = min x (1+(γ-1/3)*l) := by
    simp only [vectorMeanPrivacyLog, ite_eq_right hδ.ne', relativeGaussianLog, hlogeq,
      max_eq_right (mul_nonneg hcoef.le hl₀.le)]
    rfl
  have hlx : l ≤ x := (Real.log_le_sub_one_of_pos hx₀).trans (by linarith)
  have hJlo : aJ*l ≤ vectorMeanPrivacyLog n ε δ := by
    rw [hJ]
    exact le_min ((mul_le_of_le_one_left hl₀.le (min_le_right _ _)).trans hlx)
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hl₀.le).trans (by linarith))
  have hJhi : vectorMeanPrivacyLog n ε δ ≤ (γ+1)*l := by
    rw [hJ]
    refine (min_le_right _ _).trans ?_
    linarith
  have hsub : δ⁻¹ = x^(2/3 : ℝ)*x^(γ-2/3) := by
    rw [hδeq, Real.rpow_neg hx₀.le, inv_inv, ← Real.rpow_add hx₀]
    congr 1; ring
  have hc := transitionExample_sameDimension hx.le hεa hδ hδa.le hl hlX haJ hJlo hJhi
    (Real.one_le_rpow hx.le hη.le) hsub
  dsimp only at hc ⊢
  rw [min_eq_left hlY, max_eq_left (by linarith : (1 : ℝ) ≤ γ+1),
    show 1+(γ+1) = γ+2 by ring] at hc
  exact hc

/-- If the allowance is N^(-γ) for fixed γ > 2/3, the noise regime attains
cube risk of order N^(2/3) log N and ball risk of order N^(-1/3) log N. -/
theorem vectorMinimaxRisk_transition_polynomialBudget (γ : ℝ) (hγ : 2/3 < γ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
      δ = (n : ℝ)^(-γ) →
      let B := (n : ℝ)^(2/3 : ℝ)*Real.log (n : ℝ)
      (ENNReal.ofReal (c*B) ≤ vectorSignMinimaxRisk n n ε δ ∧
        vectorSignMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*B)) ∧
      (ENNReal.ofReal (c*B) ≤ vectorCubeMinimaxRisk n n ε δ ∧
        vectorCubeMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*B)) ∧
      (ENNReal.ofReal (c*(B/n)) ≤ vectorBallMinimaxRisk n n ε δ ∧
        vectorBallMinimaxRisk n n ε δ ≤ ENNReal.ofReal (C*(B/n))) := by
  obtain ⟨k,hk,hrate⟩ := vectorMinimaxRisk_transition_rate
  have hmin : 0 < min (γ-1/3) 1 := lt_min (by linarith) zero_lt_one
  refine ⟨k*min (min (γ-1/3) 1/4) 1,
    mul_pos hk (lt_min (div_pos hmin (by norm_num)) zero_lt_one),
    2048*(γ+2),mul_pos (by norm_num) (by linarith),?_⟩
  filter_upwards [transitionExample_polynomialBudget_data hγ] with n h ε δ hεa hδeq
  obtain ⟨hn,h₀⟩ := h
  obtain ⟨hε,hε₁,hδ,hδ₁,hΛ,hlo,hhi⟩ := h₀ hεa hδeq
  exact transitionExample_transfer hn hk.le hlo hhi
    ((hrate n n hn hn ε δ hε hε₁ hδ.le hδ₁).2.2 hΛ)


/-- With dimension ⌊N^(3/4)⌋ and mixed privacy budgets,
subsampling attains the cube risk of order N^(1/2) and the ball risk divided by dimension. -/
theorem vectorMinimaxRisk_transition_smallerDimension :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/2) : ℝ) →
      δ = (n : ℝ)^(-(3/4) : ℝ) →
      let d := ⌊(n : ℝ)^(3/4 : ℝ)⌋₊
      let B := (n : ℝ)^(1/2 : ℝ)
      (ENNReal.ofReal (c*B) ≤ vectorSignMinimaxRisk d n ε δ ∧
        vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2*B)) ∧
      (ENNReal.ofReal (c*B) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2*B)) ∧
      (ENNReal.ofReal (c*(B/d)) ≤ vectorBallMinimaxRisk d n ε δ ∧
        vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2*(B/d))) := by
  obtain ⟨k,hk,hrate⟩ := vectorMinimaxRisk_transition_subsampling
  refine ⟨k/2,by positivity,?_⟩
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hP := (tendsto_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)).comp hN
  filter_upwards [hN.eventually (eventually_gt_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (4 : ℝ)),
    hP.eventually (eventually_ge_atTop (4 : ℝ))] with n hx hl hy ε δ hεa hδeq
  dsimp only
  let x : ℝ := n
  let l := Real.log x
  let y := x^(3/4 : ℝ)
  let d := ⌊y⌋₊
  let B := x^(1/2 : ℝ)
  let t := x^(1/4 : ℝ)
  let a := Real.exp ε - 1
  change 1 < x at hx
  change 4 ≤ l at hl
  change 4 ≤ y at hy
  change a = x^(-(1/2) : ℝ) at hεa
  change δ = x^(-(3/4) : ℝ) at hδeq
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hx₀ _
  have ht₁ : 1 ≤ t := Real.one_le_rpow hx.le (by norm_num)
  have hy₀ : 0 ≤ y := Real.rpow_nonneg hx₀.le _
  have hDlo : y/2 ≤ (d : ℝ) := by
    have h := Nat.lt_floor_add_one y
    change y < (d : ℝ) + 1 at h
    linarith
  have hDhi : (d : ℝ) ≤ y := Nat.floor_le hy₀
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hd : 0 < d := by exact_mod_cast hd₀
  have hn : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) from hx₀)
  have hδ : 0 < δ := hδeq.symm ▸ Real.rpow_pos_of_pos hx₀ _
  have hδa : δ < a := by
    rw [hδeq,hεa]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
  obtain ⟨hε,hε₁,hδ₁,_⟩ := transitionExample_privacyRange hx.le (by norm_num) hεa hδ hδa
  have hs : x*δ = t := by
    nth_rw 1 [← Real.rpow_one x]
    rw [hδeq, ← Real.rpow_add hx₀]
    norm_num [t]
  have hA : x*a = B := by
    nth_rw 1 [← Real.rpow_one x]
    rw [hεa, ← Real.rpow_add hx₀]
    norm_num [B]
  have hB : B^2 = x := by
    unfold B
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
    norm_num
  have hBt : B*t = y := by
    unfold B t y
    rw [← Real.rpow_add hx₀]
    norm_num
  have hyt : y*t = x := by
    unfold y t
    rw [← Real.rpow_add hx₀]
    norm_num
  have hXi : (x*a)^2/((d : ℝ)*(x*δ)) = y/d := by
    rw [hA,hB,hs,← hyt]
    field_simp
  have hlogeq : Real.log (a/δ) = l/4 := by
    rw [hεa,hδeq,Real.log_div (Real.rpow_pos_of_pos hx₀ _).ne' (Real.rpow_pos_of_pos hx₀ _).ne',
      Real.log_rpow hx₀,Real.log_rpow hx₀]
    change _ * l - _ * l = _
    ring
  have hJ : 2 ≤ vectorMeanPrivacyLog d ε δ := by
    unfold vectorMeanPrivacyLog relativeGaussianLog
    rw [ite_eq_right hδ.ne']
    change 2 ≤ min (d : ℝ) (1 + max 0 (Real.log (a/δ)))
    rw [hlogeq, max_eq_right (by linarith : 0 ≤ l/4)]
    exact le_min (by linarith) (by linarith)
  have hSub : (x*a)^2/((d : ℝ)*(x*δ)) ≤ vectorMeanPrivacyLog d ε δ := by
    rw [hXi]
    exact ((div_le_iff₀ hd₀).2 (by linarith only [hDlo])).trans hJ
  have hsB : B/2 ≤ (d : ℝ)*min 1 ((x*δ)⁻¹) ∧ (d : ℝ)*min 1 ((x*δ)⁻¹) ≤ B := by
    rw [hs, min_eq_right (inv_le_one_of_one_le₀ ht₁), ← div_eq_mul_inv]
    exact ⟨(le_div_iff₀ ht₀).2 (by linarith only [hDlo,hBt, show B/2*t = (B*t)/2 by ring]),
      (div_le_iff₀ ht₀).2 (hBt.symm ▸ hDhi)⟩
  have htB : B/2/d ≤ min 1 ((x*δ)⁻¹) ∧ min 1 ((x*δ)⁻¹) ≤ B/d := by
    exact ⟨(div_le_iff₀ hd₀).2 (by simpa only [mul_comm (d : ℝ)] using hsB.1),
      (le_div_iff₀ hd₀).2 (by simpa only [mul_comm (d : ℝ)] using hsB.2)⟩
  have hlo : ENNReal.ofReal (k/2*B) ≤ ENNReal.ofReal (k*d*min 1 ((x*δ)⁻¹)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show k/2*B = k*(B/2) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsB.1 hk.le
  have hhi : ENNReal.ofReal (2*d*min 1 ((x*δ)⁻¹)) ≤ ENNReal.ofReal (2*B) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsB.2 (by norm_num)
  have hallo : ENNReal.ofReal (k/2*(B/d)) ≤ ENNReal.ofReal (k*min 1 ((x*δ)⁻¹)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show k/2*(B/d) = k*(B/2/d) by ring]
    exact mul_le_mul_of_nonneg_left htB.1 hk.le
  have halhi : ENNReal.ofReal (2*min 1 ((x*δ)⁻¹)) ≤ ENNReal.ofReal (2*(B/d)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htB.2 (by norm_num))
  obtain ⟨hS,hC,hBall⟩ := hrate d n hd hn hε hε₁ hδ hδ₁ (Or.inl ⟨hδa,hSub⟩)
  exact ⟨⟨hlo.trans hS.1,hS.2.trans hhi⟩,⟨hlo.trans hC.1,hC.2.trans hhi⟩,
    ⟨hallo.trans hBall.1,hBall.2.trans halhi⟩⟩


/-- At the crossover β = 1, the uniform subsample mean and the relative-scale
Gaussian release both achieve the minimax order on the sign cube. The
subsample has the stronger additive-only privacy guarantee. -/
theorem vectorSignReleases_transition_logCrossover :
    ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ)^(-(1/3) : ℝ) →
      δ = (n : ℝ)^(-(2/3) : ℝ) * Real.log (n : ℝ)^(-(1 : ℝ)) →
      let B := (n : ℝ)^(2/3 : ℝ) * Real.log (n : ℝ)
      ∃ S G : Mechanism (VectorSignRecord n) (E n) n,
        IsApproxDP S 0 δ ∧ IsApproxDP G ε δ ∧
        ∀ P : ProbabilityMeasure (VectorSignRecord n),
          let loss := fun z : E n => ENNReal.ofReal
            (‖z - ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord n))‖ ^ 2)
          mechanismRisk S (iidLaw (P : Measure (VectorSignRecord n)) n) loss ≤ ENNReal.ofReal (2*B) ∧
          mechanismRisk G (iidLaw (P : Measure (VectorSignRecord n)) n) loss ≤ ENNReal.ofReal (1538*B) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  filter_upwards [transitionExample_logBudget_data (β := 1) (by norm_num),
    hL.eventually (eventually_ge_atTop (1 : ℝ))] with n h hl ε δ hεa hδeq
  dsimp only
  obtain ⟨hn,h₀⟩ := h
  obtain ⟨_,hε₁,hδ,hδa,hδ₁,_,hJ,hδinv,_,_⟩ := h₀ hεa hδeq
  let x : ℝ := n
  let t := x^(2/3 : ℝ)
  let B := t * Real.log x
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hl' : 1 ≤ Real.log x := hl
  have hx₁ : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hε : 0 < ε := Real.one_lt_exp_iff.mp (by linarith [hδ.trans hδa])
  have hf : Measurable (vectorSignRecordValue (d := n)) := measurable_of_finite _
  have hfB (q : VectorSignRecord n) : ‖vectorSignRecordValue q‖ ≤ Real.sqrt x :=
    (vectorSignRecordValue_norm q).le
  obtain ⟨S,hS,hSR⟩ := exists_vectorSubsampleRelease hn vectorSignRecordValue hf
    (Real.sqrt_nonneg x) hfB hδ hδ₁.le
  obtain ⟨G,hG,hGR⟩ := exists_vectorRelativeGaussianRelease vectorSignRecordValue hf
    (Real.sqrt_nonneg x) hfB hn hε hε₁ hδ
  refine ⟨S,G,hS,hG, fun P => ⟨(hSR P).trans ?_,(hGR P).trans ?_⟩⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.sq_sqrt hx.le]
    calc
      _ ≤ 2*x*(x*δ)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 2*δ⁻¹ := by field_simp
      _ = 2*B := by rw [hδinv,Real.rpow_one]
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.sq_sqrt hx.le]
    change 2*(x/x)+512*x*x*relativeGaussianLog ε δ/(x*(Real.exp ε-1))^2 ≤ 1538*B
    have hA : x * (Real.exp ε - 1) = t := by
      nth_rw 1 [← Real.rpow_one x]
      rw [hεa, ← Real.rpow_add hx]
      norm_num [t]
    have hpow : x^2 / t^2 = t := by
      unfold t
      rw [← Real.rpow_natCast x, ← Real.rpow_natCast (x ^ (2/3 : ℝ)),
        ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
      norm_num
    have hN : 1 ≤ t := Real.one_le_rpow hx₁ (by norm_num)
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hN hl'
    have hJ' : relativeGaussianLog ε δ ≤ 3*Real.log x := by simpa only [show (2:ℝ)+1 = 3 by norm_num] using hJ
    have hTJ := mul_le_mul_of_nonneg_left hJ' (Real.rpow_nonneg hx.le _ : 0 ≤ t)
    rw [div_self hx.ne', hA,
      show 512*x*x*relativeGaussianLog ε δ/t^2 = 512*(x^2/t^2)*relativeGaussianLog ε δ by ring,
      hpow]
    change 2*1+512*t*relativeGaussianLog ε δ ≤ 1538*(t*Real.log x)
    change 1 ≤ t*Real.log x at hB
    linarith only [hTJ,hB]

end FormalDP
