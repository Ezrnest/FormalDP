import FormalDP.Papers.FiniteSample.VectorPackingCalibration
import FormalDP.Privacy.ApproximateDPGroup
import Mathlib.Algebra.Field.GeomSum

noncomputable section

open Set
open scoped ENNReal

namespace FormalDP

private theorem exists_empiricalMeanPacking_cardinalities {d J : ℝ} (B : ℕ)
    (hB : 0 < B) (hd : 32000 * (B : ℝ) ≤ d) (hJ : 1 ≤ J) (hJd : J ≤ d) :
    ∃ k M : ℕ, 0 < k ∧ 0 < M ∧
      (B : ℝ) * 2 ≤ Real.log M ∧ J / 16000 ≤ Real.log M ∧
      d ≤ 64000 * (B : ℝ) * J * k ∧
      2 * (k : ℝ) * Real.log M < d / 1152 := by
  let a := (4 : ℝ) * B
  let d' := d / a
  let J' := min J d'
  have hB₀ : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : 1 ≤ a := by dsimp [a]; linarith
  have hd' : 8000 ≤ d' := by
    exact (le_div_iff₀ ha).2 (by dsimp [a]; linarith)
  have hJ' : 1 ≤ J' := le_min hJ (by linarith)
  have hJd' : J' ≤ d' := min_le_right _ _
  obtain ⟨k, m, hk, hm, hkJ, hdk, hlog, hsize⟩ :=
    exists_rarePacking_cardinalities hd' (le_rfl : d' ≤ d') hJ' hJd'
  let M := m ^ B
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlogM : Real.log (M : ℝ) = (B : ℝ) * Real.log (m : ℝ) := by
    rw [show (M : ℝ) = (m : ℝ)^B from Nat.cast_pow _ _, Real.log_pow]
  have hlog2 : 1 / 2 ≤ Real.log (2 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    linarith
  have hlogm : 2 ≤ Real.log (m : ℝ) := by
    have h16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Real.log_le_log (show (0 : ℝ) < 16 by norm_num) h16
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow] at h
    norm_num at h
    linarith
  refine ⟨k, M, hk, pow_pos (by omega : 0 < m) B, ?_, ?_, ?_, ?_⟩
  · rw [hlogM]
    exact mul_le_mul_of_nonneg_left hlogm hB₀.le
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hJ'd : J / a ≤ J' := by
      apply le_min ((div_le_self (by linarith : 0 ≤ J) ha₁)) (div_le_div_of_nonneg_right hJd ha.le)
    have hJk : J' * (k : ℝ) ≤ d' := by
      have h := (le_div_iff₀ (by linarith : 0 < J')).1 hkJ
      simpa only [mul_comm] using h
    have hJlog : J / a ≤ 4000 * Real.log (m : ℝ) := by
      apply hJ'd.trans
      have h := (div_le_iff₀ (show 0 < 4000 * (k : ℝ) by positivity)).1 hlog
      apply (mul_le_mul_iff_right₀ hkR).1
      linarith
    have hh := (div_le_iff₀ ha).1 hJlog
    rw [hlogM]
    dsimp [a] at hh
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_right hdk ha.le
    have hd'a : d' * a = d := by dsimp [d']; field_simp
    rw [hd'a] at hh
    have hJ'J := mul_le_mul_of_nonneg_right (min_le_left J d') (show 0 ≤ a * (k : ℝ) by positivity)
    dsimp [a] at *
    nlinarith only [hh, hJ'J]
  · rw [hlogM]
    have h := mul_lt_mul_of_pos_left hsize hB₀
    have hd'a : d' * a = d := by dsimp [d']; field_simp
    dsimp [a] at hd'a
    nlinarith only [h, hd'a]

private theorem approxDPGeom_toReal (ε : ℝ) (r : ℕ) :
    (approxDPGeom (approxDPFactor ε) r).toReal = ∑ i ∈ Finset.range r, Real.exp ε ^ i := by
  unfold approxDPFactor
  rw [approxDPGeom_eq_sum]
  simp_rw [← ENNReal.ofReal_pow (Real.exp_nonneg ε), ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => pow_nonneg (Real.exp_nonneg ε) i), ENNReal.toReal_ofReal (Finset.sum_nonneg
      (fun i _ => pow_nonneg (Real.exp_nonneg ε) i))]

private theorem approxDPGroup_defect_toReal {ε δ : ℝ} (hδ : 0 ≤ δ) (r : ℕ) :
    (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal =
      if ε = 0 then (r : ℝ) * δ
      else δ * ((Real.exp ((r : ℝ) * ε) - 1) / (Real.exp ε - 1)) := by
  rw [ENNReal.toReal_mul, approxDPGeom_toReal, approxDPDefect, ENNReal.toReal_ofReal hδ]
  by_cases hε : ε = 0
  · simp [hε, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right hε, geom_sum_eq (by simpa using hε), ← Real.exp_nat_mul]

private theorem approxDPGroup_factor_toReal (ε : ℝ) (r : ℕ) :
    (approxDPFactor ε ^ r).toReal = Real.exp ((r : ℝ) * ε) := by
  rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ENNReal.toReal_ofReal (by positivity),
    Real.exp_nat_mul]

private theorem vectorPrivacyLog_one_le {d : ℕ} (hd : 0 < d) (ε δ : ℝ) :
    1 ≤ vectorMeanPrivacyLog d ε δ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold vectorMeanPrivacyLog
  split_ifs
  · exact hd'
  · apply le_min hd'
    unfold relativeGaussianLog
    linarith [le_max_left (0 : ℝ) (Real.log ((Real.exp ε - 1) / δ))]

private theorem vectorPrivacyLog_le_dimension (d : ℕ) (ε δ : ℝ) :
    vectorMeanPrivacyLog d ε δ ≤ d := by
  unfold vectorMeanPrivacyLog
  split_ifs <;> first | exact le_rfl | exact min_le_left _ _

private theorem vectorPrivacyLog_share {d : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    vectorMeanPrivacyLog d ε δ * ((Real.exp ε - 1) / (Real.exp ε - 1 + δ)) ≤
      3 * Real.log (1 + (Real.exp ε - 1) / δ) := by
  let a := Real.exp ε - 1
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have he : a / (a + δ) = (a / δ) / (1 + a / δ) := by field_simp; ring
  change vectorMeanPrivacyLog d ε δ * (a / (a + δ)) ≤ _
  rw [he]
  have hs := rarePacking_relative_log_share (a / δ) (div_pos ha hδ)
  refine le_trans ?_ hs
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp [vectorMeanPrivacyLog, relativeGaussianLog, hδ.ne', a]

private theorem empiricalMeanPacking_recovery
    {d n M : ℕ} {h ε δ δbar : ℝ} (hd : 0 < d) (hn : 0 < n) (hM : 0 < M)
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδbar : δ ≤ δbar)
    (hδbar1 : δbar < 1) (hL : 0 < vectorMeanPrivacyScale n ε δ)
    (hlog : vectorMeanPrivacyLog d ε δ / 16000 ≤ Real.log M)
    (hlogbar : Real.log (12 / (1 - δbar)) ≤ Real.log M / 2)
    (hhL : h ≤ (1 - δbar) / 2000000 * vectorMeanPrivacyLog d ε δ /
      vectorMeanPrivacyScale n ε δ) :
    let r := ⌈16 * (n : ℝ) * h⌉₊
    (approxDPFactor ε ^ r).toReal / (M : ℝ) +
      (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal ≤ 1 - (1 - δbar) / 2 := by
  let r := ⌈16 * (n : ℝ) * h⌉₊
  let η := (1 - δbar) / 2000000
  let a := Real.exp ε - 1
  let J := vectorMeanPrivacyLog d ε δ
  let t := 16 * η * J * (a / (a + δ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 / 2000000 := by dsimp [η]; linarith
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp hε)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < a + δ := pos_of_mul_pos_right hL hnR.le
  have hJ : 1 ≤ J := vectorPrivacyLog_one_le hd ε δ
  have hJM : J / 16000 ≤ Real.log M := hlog
  have hMP : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hgap : 0 < 1 - δbar := sub_pos.mpr hδbar1
  have hhN : ((n : ℝ) * h) ≤ η * J / (a + δ) := by
    apply (le_div_iff₀ hden).mpr
    have hb := (le_div_iff₀ hL).mp hhL
    change h * ((n : ℝ) * (a + δ)) ≤ η * J at hb
    nlinarith only [hb]
  have hceil : (r : ℝ) ≤ 16 * (n : ℝ) * h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hεa : ε ≤ a := by dsimp [a]; linarith [Real.add_one_le_exp ε]
  have hrt : (r : ℝ) * ε ≤ ε + t := by
    have h₀ := mul_le_mul_of_nonneg_right hceil hε
    have h₁ := mul_le_mul_of_nonneg_left hεa (show 0 ≤ (n : ℝ) * h by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hhN ha
    dsimp [t] at *
    have he : (η * J / (a + δ)) * a = η * J * (a / (a + δ)) := by ring
    rw [he] at h₂
    nlinarith
  have htlog : t ≤ Real.log M / 2 := by
    have h₀ : a / (a + δ) ≤ 1 := (div_le_one₀ hden).2 (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 16 * η * J by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ J by linarith)
    dsimp [t] at *
    linarith only [h₁, h₂, hJM, hJ]
  have hExp : Real.exp ε ≤ 3 :=
    (Real.exp_le_exp.mpr hε1).trans Real.exp_one_lt_three.le
  have hf : Real.exp ((r : ℝ) * ε) / M ≤ (1 - δbar) / 4 := by
    rw [← Real.exp_log hMP, ← Real.exp_sub]
    have h₁ : (r : ℝ) * ε - Real.log (M : ℝ) ≤ ε - Real.log (12 / (1 - δbar)) := by
      linarith only [hrt, htlog, hlogbar]
    refine (Real.exp_le_exp.mpr h₁).trans ?_
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 12 / (1 - δbar))).2
    have hh : (1 - δbar) / 4 * (12 / (1 - δbar)) = 3 := by field_simp; ring
    rwa [hh]
  have hg : (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal ≤
      δbar + (1 - δbar) / 4 := by
    rw [approxDPGroup_defect_toReal hδ]
    rcases hε.eq_or_lt with hzero | hpos
    · have hzero : ε = 0 := hzero.symm
      rw [ite_eq_left hzero]
      have ha0 : a = 0 := by simp [a, hzero]
      have hpδ : 0 < δ := by linarith
      have hJ1 : J = 1 := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        simp [J, vectorMeanPrivacyLog, relativeGaussianLog, hzero, hpδ.ne',
          min_eq_right hd']
      have h₁ := mul_le_mul_of_nonneg_right hceil hδ
      have h₂ := mul_le_mul_of_nonneg_right hhN hδ
      rw [ha0, zero_add, hJ1, mul_one, div_mul_cancel₀ _ hpδ.ne'] at h₂
      dsimp [η] at h₂
      nlinarith only [h₁, h₂, hδbar, hgap]
    rw [ite_eq_right hpos.ne']
    rcases hδ.eq_or_lt with hzero | hδp
    · simp only [← hzero, zero_mul]
      linarith
    have hap : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    let ρ := 48 * η
    let b := Real.log (1 + a / δ)
    have hρ : 0 ≤ ρ := by positivity
    have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
    have htb : t ≤ ρ * b := by
      have h := mul_le_mul_of_nonneg_left (vectorPrivacyLog_share (d := d) hpos hδp)
        (show 0 ≤ 16 * η by positivity)
      dsimp [t, ρ, b] at *
      nlinarith
    have heb : Real.exp b = 1 + a / δ := Real.exp_log (by positivity)
    have hc : Real.exp (ρ * b) ≤ 1 + ρ * a / δ := by
      have h := convexOn_exp.2 (show (0 : ℝ) ∈ univ from mem_univ _)
        (show b ∈ univ from mem_univ _) (sub_nonneg.mpr hρ₁) hρ (by ring : 1 - ρ + ρ = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, heb] at h
      exact h.trans_eq (by ring)
    have ht' := (Real.exp_le_exp.mpr htb).trans hc
    have hr' := Real.exp_le_exp.mpr hrt
    rw [Real.exp_add] at hr'
    have haux : Real.exp ((r : ℝ) * ε) - 1 ≤ a + Real.exp ε * ρ * a / δ := by
      have hx := mul_le_mul_of_nonneg_left ht' (Real.exp_nonneg ε)
      calc
        _ ≤ Real.exp ε * (1 + ρ * a / δ) - 1 := sub_le_sub_right (hr'.trans hx) 1
        _ = _ := by dsimp [a]; ring
    change δ * ((Real.exp ((r : ℝ) * ε) - 1) / a) ≤ _
    have h₁ : δ * ((Real.exp ((r : ℝ) * ε) - 1) / a) ≤ δ + Real.exp ε * ρ := by
      calc
        _ ≤ δ * ((a + Real.exp ε * ρ * a / δ) / a) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right haux hap.le) hδ
        _ = _ := by field_simp
    have h₂ := mul_le_mul_of_nonneg_right hExp hρ
    have hρgap : 3 * ρ ≤ (1 - δbar) / 4 := by dsimp [ρ, η]; linarith only [hgap]
    linarith only [h₁, h₂, hδbar, hρgap]
  dsimp only
  rw [approxDPGroup_factor_toReal]
  linarith only [hf, hg]

/-- In dimensions above a threshold depending only on the defect cap, the
clipped packing has both a fixed positive per-label error and the stated
logarithmic scale. All cases of zero individual budget are retained. -/
theorem exists_empiricalMeanPacking_parameters {δbar : ℝ}
    (hδbar : 0 ≤ δbar) (hδbar1 : δbar < 1) :
    ∃ D : ℕ, 0 < D ∧ ∃ c > (0 : ℝ),
      ∀ d n : ℕ, D ≤ d → 0 < n → ∀ ε δ : ℝ,
        0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δbar → 0 < vectorMeanPrivacyScale n ε δ →
        ∃ k M : ℕ, ∃ h : ℝ, 0 < k ∧ 0 < M ∧ 0 < h ∧
          2 * (k : ℝ) * Real.log M < (d : ℝ) / 1152 ∧ h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2 ∧
          c * min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2) ≤
            (k : ℝ) * h ^ 2 * ((1 - δbar) / 2) / 192 ∧
          (let r := ⌈16 * (n : ℝ) * h⌉₊
           (approxDPFactor ε ^ r).toReal / (M : ℝ) +
             (approxDPDefect δ * approxDPGeom (approxDPFactor ε) r).toReal ≤ 1 - (1 - δbar) / 2) := by
  let B := max 1 ⌈Real.log (12 / (1 - δbar))⌉₊
  let D := 32000 * B
  let η := (1 - δbar) / 2000000
  let c₀ := η ^ 2 / (64000 * (B : ℝ))
  let c := c₀ * ((1 - δbar) / 2) / 192
  have hB : 0 < B := (zero_lt_one' ℕ).trans_le (le_max_left _ _)
  have hB₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hη : 0 < η := by dsimp [η]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨D, by dsimp [D]; positivity, c, hc, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδb hL
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  have hd₀ : 0 < d := by dsimp [D] at hd; exact (by positivity : 0 < 32000 * B).trans_le hd
  have hd' : 32000 * (B : ℝ) ≤ d := by exact_mod_cast hd
  have hJ : 1 ≤ J := vectorPrivacyLog_one_le hd₀ ε δ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  obtain ⟨k, M, hk, hM, hlogB, hlog, hdk, hsize⟩ :=
    exists_empiricalMeanPacking_cardinalities B hB hd' hJ (vectorPrivacyLog_le_dimension d ε δ)
  let h₁ := 1 / (20 * Real.sqrt (k : ℝ))
  let h₂ := η * J / L
  let h := min h₁ h₂
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hh₁ : 0 < h₁ := by dsimp [h₁]; positivity
  have hh₂ : 0 < h₂ := by dsimp [h₂]; positivity
  have hh : 0 < h := lt_min hh₁ hh₂
  have hlogbar : Real.log (12 / (1 - δbar)) ≤ Real.log M / 2 := by
    have h₀ := Nat.le_ceil (Real.log (12 / (1 - δbar)))
    have h₁ : ((⌈Real.log (12 / (1 - δbar))⌉₊ : ℕ) : ℝ) ≤ B := by
      exact_mod_cast le_max_right 1 ⌈Real.log (12 / (1 - δbar))⌉₊
    linarith only [h₀, h₁, hlogB]
  have hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2 := by
    calc
      _ ≤ h₁ * (10 * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by dsimp [h₁]; field_simp; norm_num
  refine ⟨k, M, h, hk, hM, hh, hsize, hcap, ?_, ?_⟩
  · have heta : η ≤ 1 / 2000000 := by dsimp [η]; linarith
    have hcSmall : c₀ ≤ 1 / 400 := by
      dsimp [c₀]
      have hsq := (sq_le_sq₀ hη.le (by norm_num : (0 : ℝ) ≤ 1 / 2000000)).2 heta
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      apply (div_le_iff₀ (by positivity : 0 < 64000 * (B : ℝ))).2
      linarith
    let a := min 1 ((d : ℝ) * J / L ^ 2)
    have hscale₁ : c₀ * a ≤ (k : ℝ) * h₁ ^ 2 := by
      calc
        _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀.le
        _ ≤ 1 / 400 := by simpa only [mul_one] using hcSmall
        _ = _ := by
          dsimp [h₁]
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hkR.le]
          field_simp
          norm_num
    have hscale₂ : c₀ * a ≤ (k : ℝ) * h₂ ^ 2 := by
      have hD : (d : ℝ) / (64000 * (B : ℝ)) ≤ J * (k : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < 64000 * (B : ℝ))).2
        nlinarith only [hdk]
      calc
        _ ≤ c₀ * ((d : ℝ) * J / L ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le
        _ = ((d : ℝ) / (64000 * (B : ℝ))) * (η ^ 2 * J / L ^ 2) := by dsimp [c₀]; ring
        _ ≤ (J * (k : ℝ)) * (η ^ 2 * J / L ^ 2) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        _ = _ := by dsimp [h₂]; ring
    have hscale : c₀ * a ≤ (k : ℝ) * h ^ 2 := by
      rcases le_total h₁ h₂ with hle | hle
      · dsimp [h]; rw [min_eq_left hle]; exact hscale₁
      · dsimp [h]; rw [min_eq_right hle]; exact hscale₂
    change c * a ≤ (k : ℝ) * h ^ 2 * ((1 - δbar) / 2) / 192
    calc
      _ = c₀ * a * ((1 - δbar) / 2) / 192 := by dsimp [c]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale (by linarith)) (by norm_num)
  · exact empiricalMeanPacking_recovery hd₀ hn hM hh.le hε hε1 hδ hδb hδbar1 hL
      hlog hlogbar (min_le_right _ _)

end FormalDP
