import FormalDP.Papers.FiniteSample.VectorScoreRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Deterministic calibration for the Gaussian two-level score. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FormalDP

private theorem standardNormal_rightTail_le_exp (T : ℝ) (hT : 0 ≤ T) :
    (gaussianReal 0 1).real (Ioi T) ≤ Real.exp (-T^2/2) := by
  calc
    _ ≤ (gaussianReal 0 1).real {z : ℝ | T ≤ id z} :=
      measureReal_mono (fun z hz => show T ≤ id z from (show T < z from hz).le)
    _ ≤ Real.exp (-T*T) * mgf id (gaussianReal 0 1) T :=
      measure_ge_le_exp_mul_mgf T hT (integrable_exp_mul_gaussianReal T)
    _ = _ := by
      rw [mgf_id_gaussianReal, ← Real.exp_add]
      congr 1
      norm_num
      ring

private theorem exp_neg_le_inv_sqrt {t : ℝ} (ht : 1 ≤ t) : Real.exp (-t) ≤ (Real.sqrt t)⁻¹ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hroot : Real.sqrt t ≤ t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) ht0.le).mp
    rw [Real.sq_sqrt ht0.le]
    nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.sqrt_pos.mpr ht0) (hroot.trans
    (by linarith only [Real.add_one_le_exp t]))

private theorem exp_mul_sqrt_relative_le {C u t q : ℝ}
    (hC : 0 ≤ C) (hu : u ≤ t) (ht : 1 ≤ t) (hq : 0 < q)
    (hcut : 8*(C+1)*t ≤ 1+Real.log (1/q)) :
    Real.exp (C*u) * Real.sqrt q ≤ Real.exp (1/2) / Real.sqrt t := by
  have hs : Real.sqrt q = Real.exp (Real.log q/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
    congr 1
    ring
  rw [one_div, Real.log_inv] at hcut
  have hm : C*u ≤ C*t := mul_le_mul_of_nonneg_left hu hC
  have hCt : 0 ≤ C*t := mul_nonneg hC (zero_le_one.trans ht)
  calc
    _ = Real.exp (C*u+Real.log q/2) := by rw [hs, Real.exp_add]
    _ ≤ Real.exp (1/2-t) := by apply Real.exp_le_exp.mpr; nlinarith only [hcut,hm,hCt,ht]
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (exp_neg_le_inv_sqrt ht) (Real.exp_nonneg _)

/-- Calibration of all three terms in the large-L two-level score comparison.
Here a is the exponentiated pure allowance minus one, δ is the additive budget,
and C is the constant in the group exponential. -/
theorem vectorTwoLevelScore_bracket {d n a δ J C : ℝ}
    (hd : 0 < d) (hn : 0 < n) (ha : 0 < a) (ha₂ : a ≤ 2) (hδ : 0 < δ)
    (hnd : n ≤ d) (hAd : n*a ≤ d) (hC : 0 ≤ C)
    (hJ : J ≤ 1+Real.log (1/(δ/a)))
    (hlarge : 32*(C+1) ≤ min ((n*a)^2/(d*(n*δ))) (min J ((n*a)^2/d))) :
    let A := n*a
    let s := n*δ
    let q := δ/a
    let Xi := A^2/(d*s)
    let L := min Xi (min J (A^2/d))
    let t := L/(8*(C+1))
    let M := ⌈A/t⌉₊
    let B := 2*(C+1)
    let T := B*Real.sqrt t
    let u := A/(M:ℝ)
    4 ≤ t ∧ t ≤ A^2/d ∧ A/t ≤ (M:ℝ) ∧ 0 < M ∧
      1 ≤ n/(M:ℝ) ∧ 1 ≤ T ∧ t/2 ≤ u ∧ u ≤ t ∧
      (M:ℝ)*(T+1) + A*Real.exp (C*u)*
        ((gaussianReal 0 1).real (Ioi T)+Real.sqrt q) + Real.sqrt (s*(n+d))
        ≤ (2*(B+1)+3+Real.exp (1/2))*A/Real.sqrt t := by
  let A := n*a
  let s := n*δ
  let q := δ/a
  let Xi := A^2/(d*s)
  let L := min Xi (min J (A^2/d))
  let t := L/(8*(C+1))
  let M := ⌈A/t⌉₊
  let B := 2*(C+1)
  let T := B*Real.sqrt t
  let u := A/(M:ℝ)
  change 4 ≤ t ∧ t ≤ A^2/d ∧ A/t ≤ (M:ℝ) ∧ 0 < M ∧
    1 ≤ n/(M:ℝ) ∧ 1 ≤ T ∧ t/2 ≤ u ∧ u ≤ t ∧ (M:ℝ)*(T+1) + A*Real.exp (C*u)*
      ((gaussianReal 0 1).real (Ioi T)+Real.sqrt q) + Real.sqrt (s*(n+d)) ≤
      (2*(B+1)+3+Real.exp (1/2))*A/Real.sqrt t
  have hA : 0 < A := mul_pos hn ha
  have hs : 0 < s := mul_pos hn hδ
  have hq : 0 < q := div_pos hδ ha
  have hden : 0 < 8*(C+1) := by positivity
  have hden₁ : 1 ≤ 8*(C+1) := by linarith
  have ht₄ : 4 ≤ t := by
    unfold t
    exact (le_div_iff₀ hden).mpr (by
      have h : 32*(C+1) ≤ L := hlarge
      linarith only [h])
  have ht₀ : 0 < t := by linarith only [ht₄]
  have ht₁ : 1 ≤ t := by linarith only [ht₄]
  have hL : 0 ≤ L := by
    have h : 32*(C+1) ≤ L := hlarge
    linarith only [h,hC]
  have htL : t ≤ L := div_le_self hL hden₁
  have htD : t ≤ A^2/d := htL.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htXi : t ≤ Xi := htL.trans (min_le_left _ _)
  have hcut : 8*(C+1)*t ≤ 1+Real.log (1/q) := by
    have he : 8*(C+1)*t = L := by unfold t; field_simp
    rw [he]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans hJ
  have hM : A/t ≤ M := Nat.le_ceil _
  have hM₀ : (0:ℝ) < M := (div_pos hA ht₀).trans_le hM
  have hMpos : 0 < M := by exact_mod_cast hM₀
  have hX : 1 ≤ A/t := by
    apply (le_div_iff₀ ht₀).mpr
    rw [one_mul]
    apply htD.trans
    apply (div_le_iff₀ hd).mpr
    change A ≤ d at hAd
    nlinarith only [mul_le_mul_of_nonneg_left hAd hA.le]
  have hMhi : (M:ℝ) ≤ 2*A/t := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ A/t by positivity)
    change (M:ℝ) < A/t+1 at hceil
    linarith only [hceil,hX,show 2*A/t = 2*(A/t) by ring]
  have hu_le : u ≤ t := by
    exact (div_le_iff₀ hM₀).mpr (by simpa only [mul_comm] using (div_le_iff₀ ht₀).mp hM)
  have hu_ge : t/2 ≤ u := by
    apply (le_div_iff₀ hM₀).mpr
    calc
      _ ≤ t/2*(2*A/t) := mul_le_mul_of_nonneg_left hMhi (by positivity)
      _ = _ := by field_simp
  have hcount : 1 ≤ n/(M:ℝ) := by
    have hau : a ≤ u := ha₂.trans (by linarith only [hu_ge,ht₄])
    have h := (le_div_iff₀ hM₀).mp hau
    apply (le_div_iff₀ hM₀).mpr
    rw [one_mul]
    exact (mul_le_mul_iff_left₀ ha).mp (by
      change a*(M:ℝ) ≤ n*a at h
      simpa only [mul_comm] using h)
  have hrt₀ : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht₀
  have hrt₁ : 1 ≤ Real.sqrt t := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hrtSq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht₀.le
  have hB : 0 < B := by unfold B; positivity
  have hBexp : C+1 ≤ B^2/2 := by
    unfold B
    nlinarith only [hC, sq_nonneg C]
  have hT₁ : 1 ≤ T := by
    unfold T
    have hB₁ : 1 ≤ B := by unfold B; linarith only [hC]
    exact hB₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrt₁ hB.le)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT₁
  have hfirst : (M:ℝ)*(T+1) ≤ (2*(B+1))*A/Real.sqrt t := by
    have hz : T+1 ≤ (B+1)*Real.sqrt t := by unfold T; nlinarith only [hrt₁]
    calc
      _ ≤ (2*A/t)*((B+1)*Real.sqrt t) :=
        mul_le_mul hMhi hz (by positivity) (by positivity)
      _ = _ := by
        field_simp
        nlinarith only [hrtSq, congrArg (fun x : ℝ => 2*A*(B+1)*x) hrtSq]
  have hgauss : Real.exp (C*u) * (gaussianReal 0 1).real (Ioi T) ≤ 1/Real.sqrt t := by
    have hE : C*u-T^2/2 ≤ -t := by
      have hCT := mul_le_mul_of_nonneg_left hu_le hC
      have hBt := mul_le_mul_of_nonneg_right hBexp ht₀.le
      have he : T^2/2 = (B^2/2)*t := by unfold T; rw [mul_pow,hrtSq]; ring
      linarith only [hCT,hBt,he,show (C+1)*t = C*t+t by ring]
    calc
      _ ≤ Real.exp (C*u)*Real.exp (-T^2/2) :=
        mul_le_mul_of_nonneg_left (standardNormal_rightTail_le_exp T hT₀) (Real.exp_nonneg _)
      _ ≤ Real.exp (-t) := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith only [hE]
      _ ≤ _ := by rw [one_div]; exact exp_neg_le_inv_sqrt ht₁
  have hdef := exp_mul_sqrt_relative_le hC hu_le ht₁ hq hcut
  have hmid : A*Real.exp (C*u)*((gaussianReal 0 1).real (Ioi T)+Real.sqrt q) ≤
      (1+Real.exp (1/2))*A/Real.sqrt t := by
    calc
      _ = A*(Real.exp (C*u)*(gaussianReal 0 1).real (Ioi T) +
          Real.exp (C*u)*Real.sqrt q) := by ring
      _ ≤ A*(1/Real.sqrt t + Real.exp (1/2)/Real.sqrt t) :=
        mul_le_mul_of_nonneg_left (add_le_add hgauss hdef) hA.le
      _ = _ := by ring
  have hrecord : Real.sqrt (s*(n+d)) ≤ 2*A/Real.sqrt t := by
    have hx : t*(d*s) ≤ A^2 := (le_div_iff₀ (mul_pos hd hs)).mp htXi
    have hy : s*(n+d) ≤ 2*(d*s) := by
      nlinarith only [mul_le_mul_of_nonneg_left hnd hs.le]
    have hz : s*(n+d) ≤ (2*A/Real.sqrt t)^2 := by
      rw [div_pow, hrtSq]
      apply (le_div_iff₀ ht₀).mpr
      have h := mul_le_mul_of_nonneg_right hy ht₀.le
      nlinarith only [h,hx,sq_nonneg A]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hz
  refine ⟨ht₄,htD,hM,hMpos,hcount,hT₁,hu_ge,hu_le,?_⟩
  linarith only [hfirst,hmid,hrecord,show
    (2*(B+1)+3+Real.exp (1/2))*A/Real.sqrt t =
      (2*(B+1))*A/Real.sqrt t + (1+Real.exp (1/2))*A/Real.sqrt t + 2*A/Real.sqrt t by ring]

/-- A bound of size A / sqrt(t) in the two-level score gives the
corresponding privacy lower bound, including the large latent-risk case. -/
theorem vectorTwoLevelScore_risk_lower {d A t M r R C c₀ c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (ht : 0 < t) (hM : A/t ≤ M) (hr : 0 ≤ r)
    (hC : 0 < C) (hc : 0 < c) (hc₀ : c ≤ c₀) (hcC : c*C^2 ≤ 1)
    (htd : t ≤ A^2/d) (hdA : 4*A ≤ c*d)
    (htransfer : r ≤ 2*R + 2*d/M)
    (hscore : r ≤ c₀*d → d ≤ C*Real.sqrt r*A/Real.sqrt t) :
    (c/4) * (d^2*t/A^2) ≤ R := by
  let S := d^2*t/A^2
  have hS0 : 0 ≤ S := by unfold S; positivity
  have hA₂ : 0 < A^2 := sq_pos_of_pos hA
  have hM0 : 0 < M := (div_pos hA ht).trans_le hM
  have hS : S ≤ d := by
    dsimp [S]
    apply (div_le_iff₀ hA₂).mpr
    have h := (le_div_iff₀ hd).mp htd
    nlinarith only [mul_le_mul_of_nonneg_left h hd.le]
  have hscore' : c*S ≤ r := by
    by_cases h : r ≤ c₀*d
    · have hnon : 0 ≤ C*Real.sqrt r*A/Real.sqrt t := by positivity
      have hsq := (sq_le_sq₀ hd.le hnon).mpr (hscore h)
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt ht.le] at hsq
      have hsq' := (le_div_iff₀ ht).mp hsq
      have hh : S ≤ C^2*r := by
        dsimp [S]
        apply (div_le_iff₀ hA₂).mpr
        nlinarith only [hsq']
      calc
        _ ≤ c*(C^2*r) := mul_le_mul_of_nonneg_left hh hc.le
        _ = (c*C^2)*r := by ring
        _ ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcC hr
    · calc
        _ ≤ c*d := mul_le_mul_of_nonneg_left hS hc.le
        _ ≤ c₀*d := mul_le_mul_of_nonneg_right hc₀ hd.le
        _ ≤ r := le_of_not_ge h
  have hBias : d/M ≤ (A/d)*S := by
    calc
      _ ≤ d/(A/t) := div_le_div_of_nonneg_left hd.le (div_pos hA ht) hM
      _ = _ := by unfold S; field_simp
  have hratio : A/d ≤ c/4 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hdA]
  have hBias' := hBias.trans (mul_le_mul_of_nonneg_right hratio hS0)
  change (c/4)*S ≤ R
  rw [show 2*d/M = 2*(d/M) by ring] at htransfer
  nlinarith only [hscore', hBias', htransfer]

/-- Universal risk and dimension constants for the two-level score conversion. -/
theorem vectorTwoLevelScore_risk_constants {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ D > (0:ℝ), ∃ k > (0:ℝ), ∀ {d A t M r R : ℝ},
      0 < d → 0 < A → 0 < t → A/t ≤ M → 0 ≤ r → t ≤ A^2/d → D*A ≤ d →
      r ≤ 2*R + 2*d/M →
      (r ≤ c₀*d → d ≤ C*Real.sqrt r*A/Real.sqrt t) →
      k * (d^2*t/A^2) ≤ R := by
  let c := min c₀ (1/C^2)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  have hcC : c*C^2 ≤ 1 := (le_div_iff₀ (sq_pos_of_pos hC)).mp (min_le_right _ _)
  refine ⟨4/c, by positivity, c/4, by positivity, ?_⟩
  intro d A t M r R hd hA ht hM hr htd hdA hR hs
  apply vectorTwoLevelScore_risk_lower hd hA ht hM hr hC hc (min_le_left _ _) hcC htd _ hR hs
  have h := mul_le_mul_of_nonneg_left hdA hc.le
  have he : c*(4/c*A) = 4*A := by field_simp
  rwa [he] at h

/-- The chosen logarithm is exactly the capped privacy profile with the
multiplicative budget. All three terms keep their original endpoints. -/
theorem vectorTwoLevelScore_profile_eq {d A s J : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hs : 0 < s) :
    d^2 * min (A^2/(d*s)) (min J (A^2/d)) / A^2 =
      min d (min (d^2*J/A^2) (d/s)) := by
  have hnon : 0 ≤ d^2/A^2 := by positivity
  calc
    _ = (d^2/A^2)*min (A^2/(d*s)) (min J (A^2/d)) := by ring
    _ = min ((d^2/A^2)*(A^2/(d*s))) (min ((d^2/A^2)*J) ((d^2/A^2)*(A^2/d))) := by
      rw [mul_min_of_nonneg _ _ hnon, mul_min_of_nonneg _ _ hnon]
    _ = min (d/s) (min (d^2*J/A^2) d) := by
      rw [show (d^2/A^2)*(A^2/(d*s)) = d/s by field_simp,
        show (d^2/A^2)*J = d^2*J/A^2 by ring,
        show (d^2/A^2)*(A^2/d) = d by field_simp]
    _ = _ := by ac_rfl


/-- The large-L raw two-level score and fluctuation transfer imply the
whole capped privacy rate, with a universal dimension threshold. -/
theorem vectorTwoLevelScore_largeL_risk {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ D ≥ (1:ℝ), ∃ k > (0:ℝ), ∀ {d n a δ J r R : ℝ},
      0 < d → 0 < n → 0 < a → a ≤ 2 → 0 < δ → n ≤ d → D*(n*a) ≤ d →
      J ≤ 1+Real.log (1/(δ/a)) →
      let A := n*a
      let s := n*δ
      let Xi := A^2/(d*s)
      let L := min Xi (min J (A^2/d))
      let t := L/(8*(C+1))
      let M := ⌈A/t⌉₊
      let B := 2*(C+1)
      let T := B*Real.sqrt t
      let u := A/(M:ℝ)
      32*(C+1) ≤ L → 0 ≤ r → r ≤ 2*R + 2*d/(M:ℝ) →
      (r ≤ c₀*d → d ≤ C*Real.sqrt r*((M:ℝ)*(T+1) + A*Real.exp (C*u)*
        ((gaussianReal 0 1).real (Ioi T)+Real.sqrt (δ/a)) + Real.sqrt (s*(n+d)))) →
      k*min d (min (d^2*J/A^2) (d/s)) ≤ R := by
  let B := 2*(C+1)
  let Q := 2*(B+1)+3+Real.exp (1/2)
  have hQ : 0 < Q := by unfold Q B; positivity
  obtain ⟨D₀,hD₀,k₀,hk₀,hfinish⟩ := vectorTwoLevelScore_risk_constants
    (mul_pos hC hQ) hc₀
  let D := max 1 D₀
  refine ⟨D, le_max_left _ _, k₀/(8*(C+1)), by positivity, ?_⟩
  intro d n a δ J r R hd hn ha ha₂ hδ hnd hD hJ
  dsimp only
  let A := n*a
  let s := n*δ
  let Xi := A^2/(d*s)
  let L := min Xi (min J (A^2/d))
  let t := L/(8*(C+1))
  let M := ⌈A/t⌉₊
  let T := B*Real.sqrt t
  let u := A/(M:ℝ)
  intro hL hr htransfer hs
  change D*A ≤ d at hD
  have hA : 0 < A := mul_pos hn ha
  have hs0 : 0 < s := mul_pos hn hδ
  have hAd : A ≤ d := (le_mul_of_one_le_left hA.le (le_max_left _ _)).trans hD
  have hD₀' : D₀*A ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le).trans hD
  obtain ⟨ht₄, htD, hM, _, _, _, _, _, hbr⟩ := vectorTwoLevelScore_bracket
    hd hn ha ha₂ hδ hnd hAd hC.le hJ hL
  have ht : 0 < t := by change 4 ≤ t at ht₄; linarith only [ht₄]
  have hscore (h : r ≤ c₀*d) : d ≤ (C*Q)*Real.sqrt r*A/Real.sqrt t := calc
    _ ≤ C*Real.sqrt r*((M:ℝ)*(T+1) + A*Real.exp (C*u)*
        ((gaussianReal 0 1).real (Ioi T)+Real.sqrt (δ/a)) + Real.sqrt (s*(n+d))) := hs h
    _ ≤ C*Real.sqrt r*(Q*A/Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg hC.le (Real.sqrt_nonneg _))
    _ = _ := by ring
  have hrate := hfinish hd hA ht hM hr htD hD₀' htransfer hscore
  change k₀/(8*(C+1))*min d (min (d^2*J/A^2) (d/s)) ≤ R
  rw [← vectorTwoLevelScore_profile_eq hd hA hs0]
  calc
    _ = k₀*(d^2*t/A^2) := by unfold t L Xi; ring
    _ ≤ _ := hrate

/-- The sequence with d=N enters every fixed large-(L) regime,
and its capped rate equals the subsampling scale. -/
theorem vectorTwoLevelScore_transitionSequence_calibration (D L₀ : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1/3) : ℝ) →
      δ = (n : ℝ) ^ (-(2/3) : ℝ) / Real.sqrt (Real.log n) →
      let A := (n : ℝ) * (Real.exp ε - 1)
      let s := (n : ℝ) * δ
      let J := vectorMeanPrivacyLog n ε δ
      0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < Real.exp ε - 1 ∧ δ ≤ 1 ∧
        D*A ≤ n ∧ L₀ ≤ min (A^2/((n : ℝ)*s)) (min J (A^2/n)) ∧
        min (n : ℝ) (min ((n : ℝ)^2*J/A^2) ((n : ℝ)/s)) =
          (n : ℝ) ^ (2/3 : ℝ) * Real.sqrt (Real.log n) ∧
        (n : ℝ)/s = (n : ℝ) ^ (2/3 : ℝ) * Real.sqrt (Real.log n) := by
  let N : ℕ → ℝ := fun n => n
  have hN : Filter.Tendsto N Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun n => Real.log (N n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN
  have hpow : Filter.Tendsto (fun n => N n ^ (1/3 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hN
  filter_upwards [hN.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hlog.eventually (Filter.eventually_ge_atTop (max 9 (L₀^2))),
    hpow.eventually (Filter.eventually_ge_atTop D)] with n hn hl hD
  change 1 ≤ (n : ℝ) at hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  refine ⟨by exact_mod_cast hn₀, ?_⟩
  intro ε δ ha hδ
  dsimp only
  let x : ℝ := n
  let l := Real.log x
  let a := Real.exp ε - 1
  let A := x * a
  let s := x * δ
  let J := vectorMeanPrivacyLog n ε δ
  change 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < a ∧ δ ≤ 1 ∧
    D*A ≤ x ∧ L₀ ≤ min (A^2/(x*s)) (min J (A^2/x)) ∧
    min x (min (x^2*J/A^2) (x/s)) = x ^ (2/3 : ℝ) * Real.sqrt l ∧
    x/s = x ^ (2/3 : ℝ) * Real.sqrt l
  have hx : 0 < x := hn₀
  have h9 : 9 ≤ l := (le_max_left _ _).trans hl
  have hl₀ : 0 < l := by linarith
  have hroot := Real.sqrt_pos.2 hl₀
  have hsquare := Real.sq_sqrt hl₀.le
  have hroot3 : 3 ≤ Real.sqrt l := by
    have h : Real.sqrt (9 : ℝ) = 3 := by rw [← show (3 : ℝ)^2 = 9 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h ▸ Real.sqrt_le_sqrt h9
  have hrootl : Real.sqrt l ≤ l/3 := by nlinarith [mul_nonneg hroot.le (sub_nonneg.2 hroot3)]
  have hrootpow : Real.sqrt l < x ^ (1/3 : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    have h := Real.add_one_le_exp (Real.log x * (1/3 : ℝ))
    change l * (1/3 : ℝ) + 1 ≤ _ at h
    linarith
  have hrootx : Real.sqrt l ≤ x := hrootpow.le.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1/3 : ℝ) ≤ 1 by norm_num))
  change a = x ^ (-(1/3) : ℝ) at ha
  change δ = x ^ (-(2/3) : ℝ) / Real.sqrt l at hδ
  have ha₀ : 0 < a := ha.symm ▸ Real.rpow_pos_of_pos hx _
  have ha₁ : a ≤ 1 := ha.symm ▸ Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hε : 0 < ε := Real.one_lt_exp_iff.mp (by unfold a at ha₀; linarith)
  have hε₁ : ε ≤ 1 := Real.exp_le_exp.mp
    (by unfold a at ha₁; linarith [Real.add_one_le_exp (1 : ℝ)])
  have hδ₀ : 0 < δ := hδ.symm ▸ div_pos (Real.rpow_pos_of_pos hx _) hroot
  have hδa : δ < a := by
    rw [hδ, ha, div_lt_iff₀ hroot]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans_lt
      (lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hx _) (by linarith))
  have hA : A = x ^ (2/3 : ℝ) := by
    unfold A
    nth_rw 1 [← Real.rpow_one x]
    rw [ha, ← Real.rpow_add hx]
    norm_num
  have hAdiv : A ^ 2 / x = x ^ (1/3 : ℝ) := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_sub hx]
    norm_num
  have hs : s = x ^ (1/3 : ℝ) / Real.sqrt l := by
    unfold s
    rw [hδ, ← mul_div_assoc]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  have hs₀ : 0 < s := mul_pos hx hδ₀
  have hXi : A ^ 2 / (x*s) = Real.sqrt l := by
    rw [← div_div, hAdiv, hs]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (1/3 : ℝ))]
  have hlratio : l/3 ≤ Real.log (a/δ) := by
    rw [ha, hδ, Real.log_div (Real.rpow_pos_of_pos hx _).ne'
      (div_pos (Real.rpow_pos_of_pos hx _) hroot).ne',
      Real.log_div (Real.rpow_pos_of_pos hx _).ne' hroot.ne',
      Real.log_rpow hx, Real.log_rpow hx]
    have h := Real.log_nonneg (show 1 ≤ Real.sqrt l by linarith)
    change 0 ≤ Real.log (Real.sqrt l) at h
    change l/3 ≤ (-(1/3) : ℝ)*l - ((-(2/3) : ℝ)*l - Real.log (Real.sqrt l))
    linarith
  have hJ : Real.sqrt l ≤ J := by
    unfold J vectorMeanPrivacyLog relativeGaussianLog
    simp only [hδ₀.ne', if_false]
    change Real.sqrt l ≤ min x (1 + max 0 (Real.log (a/δ)))
    exact le_min hrootx (by linarith [hrootl.trans (hlratio.trans (le_max_right 0 _))])
  have hscale : D*A ≤ x :=
    (mul_le_mul_of_nonneg_right hD (mul_pos hx ha₀).le).trans_eq (by
      change x ^ (1/3 : ℝ) * A = x
      rw [hA, ← Real.rpow_add hx, show (1/3 : ℝ) + 2/3 = 1 by norm_num, Real.rpow_one])
  have hrootL : L₀ ≤ Real.sqrt l := by
    have h := Real.sqrt_le_sqrt ((le_max_right _ _).trans hl : L₀^2 ≤ l)
    rw [Real.sqrt_sq_eq_abs] at h
    exact (le_abs_self _).trans h
  have hL : min (A^2/(x*s)) (min J (A^2/x)) = Real.sqrt l := by
    rw [hXi, hAdiv, min_eq_left (le_min hJ hrootpow.le)]
  have hr : x/s = x ^ (2/3 : ℝ) * Real.sqrt l := calc
    _ = x / (x ^ (1/3 : ℝ) / Real.sqrt l) := by rw [hs]
    _ = (x / x ^ (1/3 : ℝ)) * Real.sqrt l := by rw [div_div_eq_mul_div]; ring
    _ = _ := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_sub hx]
      norm_num
  refine ⟨hε,hε₁,hδ₀,hδa,hδa.le.trans ha₁,hscale,hL.symm ▸ hrootL,?_,hr⟩
  calc
    _ = x^2 * min (A^2/(x*s)) (min J (A^2/x)) / A^2 :=
      (vectorTwoLevelScore_profile_eq hx (mul_pos hx ha₀) hs₀).symm
    _ = x^2 * (A^2/(x*s)) / A^2 := by rw [hL, hXi]
    _ = x/s := by field_simp [show A ≠ 0 from (mul_pos hx ha₀).ne']
    _ = _ := hr

end FormalDP
