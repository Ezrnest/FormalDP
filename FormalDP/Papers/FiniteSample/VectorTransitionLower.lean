import FormalDP.Papers.FiniteSample.VectorMixedPrivacyLower
import FormalDP.Papers.FiniteSample.VectorTypeRate
import FormalDP.Papers.FiniteSample.VectorTransitionRate
import FormalDP.Papers.FiniteSample.VectorRounding

/-! All-budget consequences of the large-dimension mixed privacy lower bound. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

/-- The capped large-dimension privacy lower bound in the mixed regime.
Here the pure and additive components of the effective budget are kept separate. -/
def VectorTransitionMixedPrivacyLower (D c : ℝ) : Prop :=
  ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ), 0 < ε → ε ≤ 1 →
    0 < δ → δ < Real.exp ε - 1 →
    let A := (n : ℝ) * (Real.exp ε - 1)
    let s := (n : ℝ) * δ
    let J := vectorMeanPrivacyLog d ε δ
    D * max 1 A ≤ d →
    ENNReal.ofReal (c * min (d : ℝ) (min ((d : ℝ) ^ 2 * J / A ^ 2) ((d : ℝ) / s))) ≤
      vectorSignMinimaxRisk d n ε δ

private theorem vectorTransitionRate_nonneg (d n : ℕ) (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ vectorTransitionRate d n ε δ := by
  have hJ : 0 ≤ vectorMeanPrivacyLog d ε δ := by
    unfold vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have ht : 0 ≤ (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ) (sq_nonneg _)
  unfold vectorTransitionRate
  apply le_min zero_le_one
  apply add_nonneg (by positivity)
  split_ifs
  · exact ht
  · exact le_min ht (by positivity)

private theorem vectorTransition_nonnegative_sampling_cap {r t : ℝ} (hr : 0 ≤ r) :
    min 1 (r + t) ≤ r + min 1 t := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hr)

private theorem vectorSignMinimaxRisk_transition_mixedLarge_lower
    {D c : ℝ} (hc : 0 ≤ c) (hc64 : c ≤ 1 / 64) (hmixed : VectorTransitionMixedPrivacyLower D c)
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδa : δ < Real.exp ε - 1)
    (hD : D * max 1 ((n : ℝ) * (Real.exp ε - 1)) ≤ d) :
    ENNReal.ofReal (c / 2 * (d : ℝ) * vectorTransitionRate d n ε δ) ≤ vectorSignMinimaxRisk d n ε δ := by
  let A := (n : ℝ) * (Real.exp ε - 1)
  let s := (n : ℝ) * δ
  let J := vectorMeanPrivacyLog d ε δ
  let L := vectorMeanPrivacyScale n ε δ
  let t := min ((d : ℝ) * J / L ^ 2) s⁻¹
  let r := 1 / (n : ℝ)
  let R := vectorSignMinimaxRisk d n ε δ
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hn) (hδ.trans hδa)
  have hAL : A ≤ L := by
    unfold L vectorMeanPrivacyScale A
    gcongr
    linarith
  have hJ : 0 ≤ J := by
    simp only [J, vectorMeanPrivacyLog, hδ.ne', if_false]
    exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have ht : 0 ≤ t := le_min (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ)
    (sq_nonneg _)) (by dsimp [s]; positivity)
  have hr : 0 ≤ r := by unfold r; positivity
  have hdR : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hden : A ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hA.le (hA.le.trans hAL)).mpr hAL
  have hterm : (d : ℝ) * t ≤ min ((d : ℝ) ^ 2 * J / A ^ 2) ((d : ℝ) / s) := by
    rw [show (d : ℝ) * t = min ((d : ℝ) * ((d : ℝ) * J / L ^ 2)) ((d : ℝ) * s⁻¹) by
      exact mul_min_of_nonneg _ _ hdR]
    apply min_le_min
    · rw [show (d : ℝ) * ((d : ℝ) * J / L ^ 2) = (d : ℝ) ^ 2 * J / L ^ 2 by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hJ) (sq_pos_of_pos hA) hden
    · rfl
  have hpriv : ENNReal.ofReal (c * ((d : ℝ) * min 1 t)) ≤ R := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hmixed d n hd hn ε δ hε hε1 hδ hδa hD)
    apply mul_le_mul_of_nonneg_left _ hc
    rw [mul_min_of_nonneg _ _ hdR, mul_one]
    exact min_le_min_left _ hterm
  have hsample : ENNReal.ofReal (c * ((d : ℝ) * r)) ≤ R := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (vectorSignMinimaxRisk_sampling_lower d n hn ε δ)
    calc
      _ ≤ (1 / 64) * ((d : ℝ) * r) := mul_le_mul_of_nonneg_right hc64 (mul_nonneg hdR hr)
      _ = _ := by unfold r; ring
  have hcap : vectorTransitionRate d n ε δ ≤ r + min 1 t := by
    simp only [vectorTransitionRate, hδ.ne', if_false]
    exact vectorTransition_nonnegative_sampling_cap hr
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
  calc
    _ = ENNReal.ofReal (2 * (c / 2 * (d : ℝ) * vectorTransitionRate d n ε δ)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (c * ((d : ℝ) * r) + c * ((d : ℝ) * min 1 t)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = c * ((d : ℝ) * vectorTransitionRate d n ε δ) := by ring
        _ ≤ c * ((d : ℝ) * (r + min 1 t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hdR) hc
        _ = _ := by ring
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hc (mul_nonneg hdR hr))
        (mul_nonneg hc (mul_nonneg hdR (le_min zero_le_one ht))), two_mul]
      exact add_le_add hsample hpriv

/-- Combining the large-dimension mixed privacy bound with the packing and
sampling bounds gives the transition lower bound for all admissible budgets. -/
theorem vectorMinimaxRisk_transition_lower_of_mixed {D c : ℝ}
    (hD : 1 ≤ D) (hc : 0 < c) (hmixed : VectorTransitionMixedPrivacyLower D c) :
    ∃ k > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let a := vectorTransitionRate d n ε δ
      ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorSignMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (k * a) ≤ vectorBallMinimaxRisk d n ε δ := by
  let K := 384000000000000 * D ^ 2
  let c' := min c (1 / K)
  let k := c' / 2
  have hK_lower : 384000000000000 ≤ K := by
    dsimp [K]
    nlinarith only [hD, sq_nonneg (D - 1)]
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 384000000000000).trans_le hK_lower
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hk : 0 < k := by unfold k; positivity
  have hc'K : c' ≤ 1 / K := min_le_right _ _
  have hkK : k ≤ 1 / K := (div_le_self hc'.le (by norm_num)).trans hc'K
  have hc'32768 : c' ≤ 1 / 32768 :=
    hc'K.trans (one_div_le_one_div_of_le (by norm_num) ((by norm_num : (32768 : ℝ) ≤ 384000000000000).trans hK_lower))
  have hk32768 : k ≤ 1 / 32768 := (div_le_self hc'.le (by norm_num)).trans hc'32768
  have hk256 : k ≤ 1 / 256 := hk32768.trans (by norm_num)
  have hc'64 : c' ≤ 1 / 64 := hc'32768.trans (by norm_num)
  have hmixed' : VectorTransitionMixedPrivacyLower D c' := by
    dsimp only [VectorTransitionMixedPrivacyLower]
    intro d n hd hn ε δ hε hε1 hδ hδa hfar
    have ha := hδ.trans hδa
    have hJ : 0 ≤ vectorMeanPrivacyLog d ε δ := by
      simp only [vectorMeanPrivacyLog, hδ.ne', if_false]
      exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
    apply le_trans _ (hmixed d n hd hn ε δ hε hε1 hδ hδa hfar)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) <|
      le_min (by positivity) (le_min (by positivity) (by positivity)))
  refine ⟨k, hk, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1 hΛ
  let a := vectorTransitionRate d n ε δ
  have ha : 0 ≤ a := vectorTransitionRate_nonneg d n ε hδ
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrenorm {q : ℝ} (hq : k ≤ 1 / q) :
      ENNReal.ofReal (k * (d : ℝ) * a) ≤ ENNReal.ofReal ((d : ℝ) * a / q) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show k * (d : ℝ) * a = k * ((d : ℝ) * a) by ring,
      show (d : ℝ) * a / q = (1 / q) * ((d : ℝ) * a) by ring]
    exact mul_le_mul_of_nonneg_right hq (mul_nonneg hd0.le ha)
  have hSign : ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorSignMinimaxRisk d n ε δ := by
    rcases hδ.eq_or_lt with rfl | hδpos
    · have he : 0 < ε := by
        rcases hε.eq_or_lt with rfl | he
        · simp [vectorMeanPrivacyScale] at hΛ
        · exact he
      exact (hrenorm hk32768).trans (vectorMinimaxRisk_transition_pure_lower d n hd hn he hε1).1
    · rcases le_or_gt (Real.exp ε - 1) δ with hadd | hm
      · exact (hrenorm hk256).trans
          (vectorMinimaxRisk_transition_additive_lower d n hd hn hε hδpos hδ1.le hadd).1
      · let A := (n : ℝ) * (Real.exp ε - 1)
        rcases le_or_gt (D * max 1 A) (d : ℝ) with hfar | hnear
        · have he : 0 < ε := Real.one_lt_exp_iff.mp (by linarith [hδpos.trans hm])
          exact vectorSignMinimaxRisk_transition_mixedLarge_lower hc'.le hc'64 hmixed'
            d n hd hn he hε1 hδpos hm hfar
        · have hAΛ : A ≤ vectorMeanPrivacyScale n ε δ := by
            unfold A vectorMeanPrivacyScale
            gcongr
            linarith
          have hDim : (d : ℝ) ≤ D * max 1 (vectorMeanPrivacyScale n ε δ) :=
            hnear.le.trans (mul_le_mul_of_nonneg_left (max_le_max_left _ hAΛ) (zero_le_one.trans hD))
          exact (hrenorm hkK).trans
            (vectorMinimaxRisk_transition_nearDimension_lower d n hd hn hε hε1 hδ hδ1.le hΛ hD hDim).1
  refine ⟨hSign, hSign.trans (vectorSignMinimaxRisk_le_cube d n hε hδ), ?_⟩
  calc
    ENNReal.ofReal (k * a) =
        (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (k * (d : ℝ) * a) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hd0,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hd0.le)]
      congr 1
      field_simp
    _ ≤ (d : ℝ≥0∞)⁻¹ * vectorSignMinimaxRisk d n ε δ := mul_le_mul_right hSign _
    _ ≤ vectorBallMinimaxRisk d n ε δ := vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ

/-- The two-sided transition rate on the three native record domains. -/
theorem vectorMinimaxRisk_transition_rate_of_mixed {D c : ℝ}
    (hD : 1 ≤ D) (hc : 0 < c) (hmixed : VectorTransitionMixedPrivacyLower D c) :
    ∃ k > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let a := vectorTransitionRate d n ε δ
      (ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorSignMinimaxRisk d n ε δ ∧
        vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * a)) ∧
      (ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * a)) ∧
      (ENNReal.ofReal (k * a) ≤ vectorBallMinimaxRisk d n ε δ ∧
        vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) := by
  obtain ⟨k, hk, hlow⟩ := vectorMinimaxRisk_transition_lower_of_mixed hD hc hmixed
  refine ⟨k, hk, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1 hΛ
  have h := hlow d n hd hn ε δ hε hε1 hδ hδ1 hΛ
  have h' := vectorMinimaxRisk_transition_upper d n hd hn hε hε1 hδ hδ1.le hΛ
  exact ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ⟨h.2.2, h'.2.2⟩⟩


/-- In the logarithmic mixed regime the subsampling cap is inactive, so the
transition profile is exactly the capped logarithmic profile. -/
theorem vectorTransitionRate_eq_logProfile_of_mixed (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hδ : 0 < δ) (hδa : δ < Real.exp ε - 1)
    (hJ : vectorMeanPrivacyLog d ε δ ≤ ((n : ℝ) * (Real.exp ε - 1)) ^ 2 / ((d : ℝ) * ((n : ℝ) * δ))) :
    vectorTransitionRate d n ε δ =
      min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2) := by
  let A := (n : ℝ) * (Real.exp ε - 1)
  let s := (n : ℝ) * δ
  let L := vectorMeanPrivacyScale n ε δ
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr hn) hδ
  have hds : 0 < (d : ℝ) * s := mul_pos (Nat.cast_pos.mpr hd) hs
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hn) (hδ.trans hδa)
  have hAL : A ≤ L := by
    unfold L vectorMeanPrivacyScale A
    gcongr
    linarith
  have hden : A ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hA.le (hA.le.trans hAL)).mpr hAL
  have hJ' := (le_div_iff₀ hds).mp hJ
  have h : (d : ℝ) * vectorMeanPrivacyLog d ε δ / L ^ 2 ≤ s⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (sq_pos_of_pos (hA.trans_le hAL)) hs, one_mul]
    calc
      _ = vectorMeanPrivacyLog d ε δ * ((d : ℝ) * s) := by ring
      _ ≤ A ^ 2 := hJ'
      _ ≤ L ^ 2 := hden
  simp only [vectorTransitionRate, hδ.ne', if_false]
  rw [min_eq_left h]

private theorem vectorTransitionRate_subsampling_compare_aux (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 0 < vectorMeanPrivacyScale n ε δ)
    (hscale : vectorMeanPrivacyScale n ε δ ^ 2 ≤
      4 * ((n : ℝ) * δ) * ((d : ℝ) * vectorMeanPrivacyLog d ε δ)) :
    let b := min 1 (((n : ℝ) * δ)⁻¹)
    b / 4 ≤ vectorTransitionRate d n ε δ ∧ vectorTransitionRate d n ε δ ≤ 2 * b := by
  let s := (n : ℝ) * δ
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  let x := 1 / (n : ℝ)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := mul_pos hn0 hδ
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hxs : x ≤ s⁻¹ := by
    rw [show x = (n : ℝ)⁻¹ by unfold x; rw [one_div]]
    apply inv_anti₀ hs
    unfold s
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 hn0.le
  have hscale' : s⁻¹ / 4 ≤ t := by
    unfold t
    rw [← one_div, div_div, div_le_div_iff₀ (by positivity : 0 < s * 4) (sq_pos_of_pos hΛ), one_mul]
    simpa only [s, mul_assoc, mul_left_comm, mul_comm] using hscale
  have hcap : s⁻¹ / 4 ≤ min t s⁻¹ :=
    le_min hscale' (div_le_self (inv_nonneg.mpr hs.le) (by norm_num))
  simp only [vectorTransitionRate, hδ.ne', if_false]
  change min 1 s⁻¹ / 4 ≤ min 1 (x + min t s⁻¹) ∧ min 1 (x + min t s⁻¹) ≤ 2 * min 1 s⁻¹
  constructor
  · rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ?_
    rw [← div_eq_mul_inv]
    exact (min_le_right _ _).trans (hcap.trans (le_add_of_nonneg_left hx0))
  · rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ?_
    exact (min_le_right _ _).trans (by linarith only [hxs, min_le_right t (s⁻¹)])

set_option maxHeartbeats 500000 in
/-- Under the subsampling condition, the normalized
transition profile is equivalent to the capped inverse additive budget. -/
theorem vectorTransitionRate_subsampling_compare (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcase : (δ < Real.exp ε - 1 ∧
        ((n : ℝ) * (Real.exp ε - 1)) ^ 2 / ((d : ℝ) * ((n : ℝ) * δ)) ≤ vectorMeanPrivacyLog d ε δ) ∨
      (Real.exp ε - 1 ≤ δ ∧ vectorMeanPrivacyScale n ε δ ≤ (d : ℝ))) :
    let b := min 1 (((n : ℝ) * δ)⁻¹)
    b / 4 ≤ vectorTransitionRate d n ε δ ∧ vectorTransitionRate d n ε δ ≤ 2 * b := by
  let a := Real.exp ε - 1
  let A := (n : ℝ) * a
  let s := (n : ℝ) * δ
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp hε)
  have hA : 0 ≤ A := mul_nonneg hn0.le ha
  have hs : 0 < s := mul_pos hn0 hδ
  have hsum : L = A + s := by unfold L vectorMeanPrivacyScale A a s; ring
  have hΛ : 0 < L := by rw [hsum]; positivity
  apply vectorTransitionRate_subsampling_compare_aux d n hn hδ hδ1 hΛ
  change L ^ 2 ≤ 4 * s * ((d : ℝ) * J)
  rcases hcase with ⟨hm, hXi⟩ | ⟨hadd, hdL⟩
  · have hsA : s ≤ A := mul_le_mul_of_nonneg_left hm.le hn0.le
    have hL2A : L ≤ 2 * A := by linarith only [hsA, hsum]
    have hXi' : A ^ 2 ≤ J * ((d : ℝ) * s) :=
      (div_le_iff₀ (mul_pos hd0 hs)).mp hXi
    calc
      _ ≤ (2 * A) ^ 2 := (sq_le_sq₀ hΛ.le (by positivity)).mpr hL2A
      _ = 4 * A ^ 2 := by ring
      _ ≤ 4 * (J * ((d : ℝ) * s)) := mul_le_mul_of_nonneg_left hXi' (by positivity)
      _ = _ := by ring
  · have hAs : A ≤ s := mul_le_mul_of_nonneg_left hadd hn0.le
    have hL2s : L ≤ 2 * s := by linarith only [hAs, hsum]
    have hJ : J = 1 := by
      have hlog : Real.log (a / δ) ≤ 0 :=
        Real.log_nonpos (div_nonneg ha hδ.le) ((div_le_one₀ hδ).mpr hadd)
      simp [J, vectorMeanPrivacyLog, relativeGaussianLog, hδ.ne', ← show a = Real.exp ε - 1 by rfl,
        max_eq_left hlog, min_eq_right hd1]
    rw [hJ, mul_one]
    calc
      _ ≤ 2 * s * (d : ℝ) := by
        simpa only [pow_two] using mul_le_mul hL2s hdL hΛ.le (by positivity : 0 ≤ 2 * s)
      _ ≤ _ := by nlinarith only [mul_nonneg hs.le hd0.le]


/-- In the subsampling regime, the transition lower bound gives the
matching rate when combined with the calibrated subsampling upper bound. -/
theorem vectorMinimaxRisk_subsampling_regime_of_transition_lower
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ k : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 ≤ k)
    (hcase : (δ < Real.exp ε - 1 ∧
        ((n : ℝ) * (Real.exp ε - 1)) ^ 2 / ((d : ℝ) * ((n : ℝ) * δ)) ≤ vectorMeanPrivacyLog d ε δ) ∨
      (Real.exp ε - 1 ≤ δ ∧ vectorMeanPrivacyScale n ε δ ≤ (d : ℝ)))
    (hlower : ENNReal.ofReal (k * (d : ℝ) * vectorTransitionRate d n ε δ) ≤
      vectorSignMinimaxRisk d n ε δ) :
    let b := min 1 (((n : ℝ) * δ)⁻¹)
    (ENNReal.ofReal (k / 4 * (d : ℝ) * b) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * (d : ℝ) * b)) ∧
    (ENNReal.ofReal (k / 4 * (d : ℝ) * b) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * (d : ℝ) * b)) ∧
    (ENNReal.ofReal (k / 4 * b) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * b)) := by
  let b := min 1 (((n : ℝ) * δ)⁻¹)
  have hb : b / 4 ≤ vectorTransitionRate d n ε δ :=
    (vectorTransitionRate_subsampling_compare d n hd hn hε hδ hδ1 hcase).1
  have hs : ENNReal.ofReal (k / 4 * (d : ℝ) * b) ≤ vectorSignMinimaxRisk d n ε δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlower
    rw [show k / 4 * (d : ℝ) * b = k * (d : ℝ) * (b / 4) by ring]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg hk (Nat.cast_nonneg _))
  have hc := hs.trans (vectorSignMinimaxRisk_le_cube d n hε hδ.le)
  have hBall : ENNReal.ofReal (k / 4 * b) ≤ vectorBallMinimaxRisk d n ε δ := by
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ.le)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (k / 4 * (d : ℝ) * b) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hd0,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hd0.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hs _
  have hu := vectorMinimaxRisk_subsampling_upper d n hn hε hδ hδ1
  exact ⟨⟨hs, hu.1⟩, ⟨hc, hu.2.1⟩, ⟨hBall, hu.2.2⟩⟩


/-- The all-dimensional mixed-budget privacy term after the actual two-level comparison. -/
theorem vectorSignMinimaxRisk_mixedPrivacy_lower :
    ∃ D ≥ (1 : ℝ), ∃ c > (0 : ℝ), VectorTransitionMixedPrivacyLower D c := by
  obtain ⟨D,hD,c,hc,h⟩ := vectorSignMinimaxRisk_mixedPrivacy_lower_of_largeL
    vectorSignMinimaxRisk_twoLevel_largeL_lower
  exact ⟨D,hD,c,hc,fun d n hd hn ε δ => h d n hd hn (ε := ε) (δ := δ)⟩

/-- The unrestricted transition lower bound on all three
domains, with a single universal constant. -/
theorem vectorMinimaxRisk_transition_lower :
    ∃ k > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let a := vectorTransitionRate d n ε δ
      ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorSignMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (k * a) ≤ vectorBallMinimaxRisk d n ε δ := by
  obtain ⟨D,hD,c,hc,h⟩ := vectorSignMinimaxRisk_mixedPrivacy_lower
  exact vectorMinimaxRisk_transition_lower_of_mixed hD hc h

/-- The full vector minimax transition, including
exact equality of the cube risks and the three zero-budget values. -/
theorem vectorMinimaxRisk_transition_rate :
    ∃ k > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 →
      let Λ := vectorMeanPrivacyScale n ε δ
      let a := vectorTransitionRate d n ε δ
      vectorSignMinimaxRisk d n ε δ = vectorCubeMinimaxRisk d n ε δ ∧
      (Λ = 0 → vectorSignMinimaxRisk d n ε δ = d ∧ vectorCubeMinimaxRisk d n ε δ = d ∧
        vectorBallMinimaxRisk d n ε δ = 1) ∧
      (0 < Λ →
        (ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorSignMinimaxRisk d n ε δ ∧
          vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * a)) ∧
        (ENNReal.ofReal (k * (d : ℝ) * a) ≤ vectorCubeMinimaxRisk d n ε δ ∧
          vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * a)) ∧
        (ENNReal.ofReal (k * a) ≤ vectorBallMinimaxRisk d n ε δ ∧
          vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a))) := by
  obtain ⟨D,hD,c,hc,h⟩ := vectorSignMinimaxRisk_mixedPrivacy_lower
  obtain ⟨k,hk,hrate⟩ := vectorMinimaxRisk_transition_rate_of_mixed hD hc h
  refine ⟨k,hk,fun d n hd hn ε δ hε hε₁ hδ hδ₁ => ?_⟩
  exact ⟨vectorSignMinimaxRisk_eq_cube d n hε hδ,
    vectorMinimaxRisk_zero_scale d n hd hn hε hδ,
    hrate d n hd hn ε δ hε hε₁ hδ hδ₁⟩

/-- Subsampling matches the unrestricted risk in both
the mixed and additive-dominated subsampling regimes. -/
theorem vectorMinimaxRisk_transition_subsampling :
    ∃ c > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ},
      0 ≤ ε → ε ≤ 1 → 0 < δ → δ < 1 →
      ((δ < Real.exp ε - 1 ∧
        ((n : ℝ) * (Real.exp ε - 1)) ^ 2 / ((d : ℝ) * ((n : ℝ) * δ)) ≤ vectorMeanPrivacyLog d ε δ) ∨
        (Real.exp ε - 1 ≤ δ ∧ vectorMeanPrivacyScale n ε δ ≤ (d : ℝ))) →
      let b := min 1 (((n : ℝ) * δ)⁻¹)
      (ENNReal.ofReal (c * (d : ℝ) * b) ≤ vectorSignMinimaxRisk d n ε δ ∧
        vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * (d : ℝ) * b)) ∧
      (ENNReal.ofReal (c * (d : ℝ) * b) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * (d : ℝ) * b)) ∧
      (ENNReal.ofReal (c * b) ≤ vectorBallMinimaxRisk d n ε δ ∧
        vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * b)) := by
  obtain ⟨k,hk,hlow⟩ := vectorMinimaxRisk_transition_lower
  refine ⟨k/4,by positivity,?_⟩
  intro d n hd hn ε δ hε hε₁ hδ hδ₁ hcase
  have hΛ : 0 < vectorMeanPrivacyScale n ε δ :=
    mul_pos (Nat.cast_pos.mpr hn) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.one_le_exp hε)) hδ)
  exact vectorMinimaxRisk_subsampling_regime_of_transition_lower d n hd hn hε hδ hδ₁.le
    hk.le hcase (hlow d n hd hn ε δ hε hε₁ hδ.le hδ₁ hΛ).1

/-- The unrestricted logarithmic rate in the mixed regime
where the logarithmic term is at most the scaled budget ratio. -/
theorem vectorMinimaxRisk_transition_logarithmic :
    ∃ c > (0 : ℝ), ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ},
      0 ≤ ε → ε ≤ 1 → 0 < δ → δ < 1 → δ < Real.exp ε - 1 →
      vectorMeanPrivacyLog d ε δ ≤ ((n : ℝ) * (Real.exp ε - 1)) ^ 2 / ((d : ℝ) * ((n : ℝ) * δ)) →
      let b := min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2)
      (ENNReal.ofReal (c * (d : ℝ) * b) ≤ vectorSignMinimaxRisk d n ε δ ∧
        vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * b)) ∧
      (ENNReal.ofReal (c * (d : ℝ) * b) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * (d : ℝ) * b)) ∧
      (ENNReal.ofReal (c * b) ≤ vectorBallMinimaxRisk d n ε δ ∧
        vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * b)) := by
  obtain ⟨c,hc,hrate⟩ := vectorMinimaxRisk_transition_rate
  refine ⟨c,hc,?_⟩
  intro d n hd hn ε δ hε hε₁ hδ hδ₁ hδa hJ
  have hΛ : 0 < vectorMeanPrivacyScale n ε δ :=
    mul_pos (Nat.cast_pos.mpr hn) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.one_le_exp hε)) hδ)
  have h := (hrate d n hd hn ε δ hε hε₁ hδ.le hδ₁).2.2 hΛ
  rwa [vectorTransitionRate_eq_logProfile_of_mixed d n hd hn hδ hδa hJ] at h

end FormalDP
