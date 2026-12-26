import FormalDP.PrivateStatistics.RandomCopyPrivacy
import FormalDP.Papers.FiniteSample.VectorMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace FormalDP

/-- The exact binomial group-recovery expression is at most one half
at the packing's simultaneous multiplicative and additive thresholds. -/
theorem rareLabelRecovery_le_half (n M : ℕ) {p ε δ : ℝ}
    (hM : 16 ≤ M) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hMul : (n : ℝ) * p * (Real.exp ε - 1) ≤ (Real.log M) / 2)
    (hZero : ε = 0 → (n : ℝ) * p * δ ≤ 1 / 4)
    (hAdd : 0 < ε → 0 < δ →
      (n : ℝ) * p * (Real.exp ε - 1) ≤ Real.log (1 + (Real.exp ε - 1) / δ) / 4) :
    (1 + p * (Real.exp ε - 1)) ^ n / (M : ℝ) +
      (if ε = 0 then (n : ℝ) * p * δ
       else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2 := by
  let v := Real.exp ε - 1
  let x := (n : ℝ) * p * v
  let mom := (1 + p * v) ^ n
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.one_le_exp hε)
  have hM16 : (16 : ℝ) ≤ M := by exact_mod_cast hM
  have hMP : (0 : ℝ) < M := by linarith
  have hm : mom ≤ Real.exp x := by
    calc
      _ ≤ Real.exp (p * v) ^ n := pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (p * v)) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  have hfirst : mom / (M : ℝ) ≤ 1 / 4 := by
    apply (div_le_iff₀ hMP).2
    refine hm.trans ((Real.exp_le_exp.mpr hMul).trans ?_)
    rw [Real.exp_half, Real.exp_log hMP]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hMP.le]
    nlinarith [mul_nonneg hMP.le (sub_nonneg.mpr hM16)]
  change mom / (M : ℝ) + (if ε = 0 then (n : ℝ) * p * δ else δ * (mom - 1) / v) ≤ _
  rcases hε.eq_or_lt with hzer | hpos
  · rw [ite_eq_left hzer.symm]
    linarith [hZero hzer.symm]
  rw [ite_eq_right hpos.ne']
  rcases hδ.eq_or_lt with hz | hδpos
  · simp only [← hz, zero_mul, zero_div, add_zero]
    linarith
  have hvp : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  let L := Real.log (1 + v / δ)
  have hL : Real.exp L = 1 + v / δ := Real.exp_log (by positivity)
  have hc : Real.exp (L / 4) ≤ 3 / 4 + (1 / 4) * Real.exp L := by
    have hh := convexOn_exp.2 (show (0 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (show L ∈ Set.univ from Set.mem_univ _) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hh
    simpa only [div_eq_mul_inv, mul_comm L, one_mul] using hh
  have hupper := hm.trans ((Real.exp_le_exp.mpr (hAdd hpos hδpos)).trans hc)
  rw [hL] at hupper
  have hlast : δ * (mom - 1) / v ≤ 1 / 4 := by
    apply (div_le_iff₀ hvp).2
    have hh : mom - 1 ≤ v / (4 * δ) := by
      linarith [show (1 / 4 : ℝ) * (v / δ) = v / (4 * δ) by ring]
    have h := mul_le_mul_of_nonneg_left hh hδ
    rw [show δ * (v / (4 * δ)) = 1 / 4 * v by field_simp] at h
    exact h
  linarith

/-- The relative logarithmic factor times the multiplicative share is
controlled by the log that absorbs group-privacy defects. -/
theorem rarePacking_relative_log_share (u : ℝ) (hu : 0 < u) :
    (1 + max 0 (Real.log u)) * (u / (1 + u)) ≤ 3 * Real.log (1 + u) := by
  have hden : 0 < 1 + u := by positivity
  have hlog : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hden)
    rw [Real.log_inv] at h
    have he : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp; ring
    linarith
  have hz : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  rcases le_total u 1 with hu1 | hu1
  · have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
    rw [max_eq_left hl, add_zero, one_mul]
    linarith
  have hu2 : u / (1 + u) ≤ 1 := (div_le_one₀ hden).2 (by linarith)
  have hlog2 : 1 / 2 ≤ Real.log (1 + u) := by
    apply le_trans _ hlog
    exact (le_div_iff₀ hden).2 (by linarith)
  have hle : Real.log u ≤ Real.log (1 + u) := Real.log_le_log hu (by linarith)
  rw [max_eq_right (Real.log_nonneg hu1)]
  have hh := mul_le_mul_of_nonneg_left hu2 (by linarith [Real.log_nonneg hu1] :
    0 ≤ 1 + Real.log u)
  linarith


/-- Dyadic label counts with enough entropy for recovery and a sufficiently
small logarithmic cardinality for simultaneous random-sign separation. -/
theorem exists_rarePacking_cardinalities {d D J : ℝ}
    (hd : 8000 ≤ d) (hD : D ≤ d) (hJ : 1 ≤ J) (hJD : J ≤ D) :
    ∃ k M : ℕ, 0 < k ∧ 16 ≤ M ∧
      (k : ℝ) ≤ D / J ∧ D ≤ 16000 * J * k ∧
      d / (4000 * k) ≤ Real.log M ∧ 2 * (k : ℝ) * Real.log M < d / 288 := by
  let q := D / (8000 * J)
  let k := max 1 ⌊q⌋₊
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hD0 : 0 ≤ D := zero_le_one.trans (hJ.trans hJD)
  have hq : 0 ≤ q := div_nonneg hD0 (by positivity)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left 1 ⌊q⌋₊)
  have hkQ : (k : ℝ) ≤ D / J := by
    unfold k
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le ((one_le_div hJ0).2 hJD)
    apply (Nat.floor_le hq).trans
    unfold q
    apply div_le_div_of_nonneg_left hD0 hJ0
    linarith
  have hDk : D ≤ 16000 * J * k := by
    have hf : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf' : (⌊q⌋₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right 1 ⌊q⌋₊)
    have hqk : q ≤ 2 * k := by linarith
    have h0 := (div_le_iff₀ (by positivity : 0 < 8000 * J)).1 hqk
    nlinarith only [h0]
  let u := d / (1000 * (k : ℝ))
  have hu : 8 ≤ u := by
    apply (le_div_iff₀ (by positivity : 0 < 1000 * (k : ℝ))).2
    by_cases hk' : k = 1
    · simp only [hk', Nat.cast_one]
      linarith
    have hpre : k = ⌊q⌋₊ := by
      unfold k at hk' ⊢
      apply max_eq_right
      by_contra! hh
      apply hk'
      exact max_eq_left hh.le
    have hkq : (k : ℝ) ≤ q := by rw [hpre]; exact Nat.floor_le hq
    have hDen := (le_div_iff₀ (by positivity : 0 < 8000 * J)).1 hkq
    have hx := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (k : ℝ))
    nlinarith only [hD, hDen, hx]
  let l := ⌊u⌋₊
  let M := 2 ^ l
  have hl4 : 4 ≤ l := Nat.le_floor (by norm_num; linarith)
  have hM : 16 ≤ M := by
    change 2 ^ 4 ≤ 2 ^ l
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hl4
  have hl : (l : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hl' : u / 2 ≤ l := by
    have hh : u < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    linarith
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLog : Real.log (M : ℝ) = (l : ℝ) * Real.log 2 := by
    unfold M
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  refine ⟨k, M, hk, hM, hkQ, hDk, ?_, ?_⟩
  · rw [hLog]
    have h := mul_le_mul hl' hlog2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ l)
    have he : u / 2 * (1 / 2) = d / (4000 * k) := by unfold u; ring
    rwa [he] at h
  · rw [hLog]
    have hh := mul_le_mul hl hlog2le (by linarith [hlog2] : 0 ≤ Real.log (2 : ℝ))
      (by linarith : 0 ≤ u)
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (k : ℝ) by positivity)
    have hu' : 2 * (k : ℝ) * u = d / 500 := by dsimp [u]; field_simp; norm_num
    rw [mul_one, hu'] at h
    nlinarith only [h, hd]


/-- Parameters for multi-type packing with a universal constant.
Dyadic label counts give the same lower rate as a rounded-down exponential count. -/
theorem exists_vectorRarePacking_parameters (d n : ℕ) (hd : 8000 ≤ d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hLa : 0 < vectorMeanPrivacyScale n ε δ) :
    let B := max 1 (vectorMeanPrivacyScale n ε δ)
    let D := min (d : ℝ) B
    let J := if δ = 0 then D else min D (relativeGaussianLog ε δ)
    ∃ k M : ℕ, ∃ p : ℝ, 0 < k ∧ 16 ≤ M ∧ 0 ≤ p ∧ (k : ℝ) * p ≤ 1 ∧
      2 * (k : ℝ) * Real.log M < (d : ℝ) / 288 ∧
      D * J / B ^ 2 ≤ 1000000000000 * (k : ℝ) * p ^ 2 ∧
      (1 + p * (Real.exp ε - 1)) ^ n / (M : ℝ) +
        (if ε = 0 then (n : ℝ) * p * δ
          else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2 := by
  let v := Real.exp ε - 1
  let L := vectorMeanPrivacyScale n ε δ
  let B := max 1 L
  let D := min (d : ℝ) B
  let J := if δ = 0 then D else min D (relativeGaussianLog ε δ)
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.one_le_exp hε)
  have hdR : (8000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hL : L ≤ B := le_max_right _ _
  have hD : 1 ≤ D := le_min (by linarith) hB1
  have hDB : D ≤ B := min_le_right _ _
  have hDd : D ≤ d := min_le_left _ _
  have hJ : 1 ≤ J := by
    unfold J
    split_ifs
    · exact hD
    · exact le_min hD (by unfold relativeGaussianLog; linarith [le_max_left 0 (Real.log (v / δ))])
  have hJD : J ≤ D := by unfold J; split_ifs <;> first | exact le_rfl | exact min_le_left _ _
  obtain ⟨k, M, hk, hM, hkJ, hDk, hLog, hgeom⟩ := exists_rarePacking_cardinalities hdR hDd hJ hJD
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  let p := D / (1000000 * B * (k : ℝ))
  have hp : 0 ≤ p := div_nonneg (zero_le_one.trans hD) (by positivity)
  have hkp : (k : ℝ) * p ≤ 1 := by
    have h : (k : ℝ) * p = D / (1000000 * B) := by unfold p; field_simp
    rw [h, div_le_one₀ (by positivity)]
    linarith
  have hN : 0 ≤ (n : ℝ) := by positivity
  have hNv : (n : ℝ) * v ≤ B := by
    apply le_trans _ hL
    unfold L vectorMeanPrivacyScale
    linarith [mul_nonneg hN hδ]
  have hpB : p * B = D / (1000000 * (k : ℝ)) := by
    unfold p
    field_simp
  have hx : (n : ℝ) * p * v ≤ D / (1000000 * (k : ℝ)) := by
    rw [← hpB]
    calc
      _ = p * ((n : ℝ) * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNv hp
  have hMul : (n : ℝ) * p * v ≤ Real.log M / 2 := by
    apply hx.trans
    have hs : D / (1000000 * (k : ℝ)) ≤ (d : ℝ) / (8000 * (k : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h := mul_le_mul_of_nonneg_right hDd hk0.le
      nlinarith only [h, mul_nonneg hd0 hk0.le]
    have h := div_le_div_of_nonneg_right hLog (show (0 : ℝ) ≤ 2 by norm_num)
    rw [div_div] at h
    exact hs.trans (by convert h using 1; ring)
  have hZero : ε = 0 → (n : ℝ) * p * δ ≤ 1 / 4 := by
    intro hzero
    have hv0 : v = 0 := by simp [v, hzero]
    have hδp : δ ≠ 0 := by
      intro h
      have he : L = 0 := by simp [L, vectorMeanPrivacyScale, hzero, h]
      exact (ne_of_gt hLa) he
    have hJ' : J = 1 := by
      unfold J relativeGaussianLog
      simp [hδp, hzero, min_eq_right hD]
    have hNδ : (n : ℝ) * δ ≤ B := by simpa [L, vectorMeanPrivacyScale, hzero] using hL
    have hDk' : D ≤ 16000 * k := by simpa [hJ'] using hDk
    calc
      _ = p * ((n : ℝ) * δ) := by ring
      _ ≤ p * B := mul_le_mul_of_nonneg_left hNδ hp
      _ ≤ _ := by
        rw [hpB, div_le_iff₀ (by positivity)]
        linarith
  have hAdd : 0 < ε → 0 < δ →
      (n : ℝ) * p * v ≤ Real.log (1 + v / δ) / 4 := by
    intro hεp hδp
    have hvp : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hεp)
    have hsum : 0 < v + δ := add_pos hvp hδp
    let f := v / (v + δ)
    have hf : 0 ≤ f := div_nonneg hv hsum.le
    have he : (n : ℝ) * p * v = (D / (1000000 * (k : ℝ))) * (L / B) * f := by
      dsimp [L, vectorMeanPrivacyScale, p, f]
      change _ = (D / (1000000 * ↑k)) * ((↑n * (v + δ)) / B) * (v / (v + δ))
      field_simp
    rw [he]
    have hbound : J * f ≤ 3 * Real.log (1 + v / δ) := by
      have hJ' : J ≤ 1 + max 0 (Real.log (v / δ)) := by
        simp only [J, ite_eq_right hδp.ne', relativeGaussianLog]
        exact min_le_right _ _
      have hr : f = (v / δ) / (1 + v / δ) := by
        dsimp [f]
        field_simp
        ring
      rw [hr]
      exact (mul_le_mul_of_nonneg_right hJ' (by positivity)).trans
        (rarePacking_relative_log_share (v / δ) (div_pos hvp hδp))
    have hDk' : D / (1000000 * (k : ℝ)) ≤ (16000 / 1000000 : ℝ) * J := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [hDk]
    have hlog : 0 ≤ Real.log (1 + v / δ) := Real.log_nonneg (by
      have h := div_nonneg hv hδ
      linarith)
    calc
      _ ≤ (D / (1000000 * (k : ℝ))) * f := by
        apply mul_le_mul_of_nonneg_right _ hf
        exact mul_le_of_le_one_right (by positivity) ((div_le_one₀ hB).2 hL)
      _ ≤ ((16000 / 1000000 : ℝ) * J) * f := mul_le_mul_of_nonneg_right hDk' hf
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hbound (by norm_num : 0 ≤ (16000 / 1000000 : ℝ))
        nlinarith only [hb, hlog]
  refine ⟨k, M, p, hk, hM, hp, hkp, hgeom, ?_,
    rareLabelRecovery_le_half n M hM hp hε hδ hMul hZero hAdd⟩
  have hkD : (k : ℝ) * J ≤ D := (le_div_iff₀ hJ0).1 hkJ
  have hD' : D * J ≤ D ^ 2 / (k : ℝ) := by
    apply (le_div_iff₀ hk0).2
    have h := mul_le_mul_of_nonneg_left hkD (zero_le_one.trans hD)
    nlinarith only [h]
  refine (div_le_div_of_nonneg_right hD' (sq_nonneg B)).trans_eq ?_
  dsimp [p]
  field_simp
  ring

end FormalDP
end
