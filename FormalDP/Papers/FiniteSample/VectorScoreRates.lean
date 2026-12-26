import FormalDP.Papers.FiniteSample.VectorMean
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace FormalDP

/-- The squared-risk implication of the joint score comparison for independent
rows, allowing the high-risk case to saturate at the squared radius. -/
theorem vectorHighDimIndependentScore_risk_lower {d R A D C : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 1 ≤ C)
    (hV : 0 < A ^ 2 + D)
    (hscore : R ≤ d / 48 → d / 12 ≤ C * Real.sqrt R * (A + Real.sqrt D)) :
    d * min 1 (d / (A ^ 2 + D)) / (288 * C ^ 2) ≤ R := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hden : 0 < 288 * C ^ 2 := by positivity
  have hC2 : 1 ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  by_cases h : R ≤ d / 48
  · have hscore' := hscore h
    have hu : 0 ≤ C * Real.sqrt R * (A + Real.sqrt D) :=
      mul_nonneg (mul_nonneg hC0.le (Real.sqrt_nonneg _)) (add_nonneg hA (Real.sqrt_nonneg _))
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ d / 12) hu).2 hscore'
    rw [mul_pow, mul_pow, Real.sq_sqrt hR] at hsq
    have hbound : (A + Real.sqrt D) ^ 2 ≤ 2 * (A ^ 2 + D) := by
      nlinarith [sq_nonneg (A - Real.sqrt D), Real.sq_sqrt hD]
    have hsq' := hsq.trans (mul_le_mul_of_nonneg_left hbound (mul_nonneg (sq_nonneg C) hR))
    calc
      _ ≤ d * (d / (A ^ 2 + D)) / (288 * C ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le
      _ ≤ R := by
        rw [mul_div_assoc, div_div, ← mul_div_assoc, ← pow_two]
        apply (div_le_iff₀ (mul_pos hV hden)).2
        nlinarith only [hsq']
  · calc
      _ ≤ d * 1 / (288 * C ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
      _ ≤ d / 48 := by
        rw [mul_one]
        apply div_le_div_of_nonneg_left hd.le (by norm_num)
        nlinarith only [hC2]
      _ ≤ R := le_of_not_ge h

/-- In the high-dimensional subsampling regime the independent-row
comparison's variance scale is at most a constant times `n δ d`. -/
theorem vectorHighDimSubsampling_volume {d n v δ c₀ C₀ : ℝ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hc₀ : 0 < c₀)
    (hdim : c₀ * n ≤ d) (hbudget : n * v ^ 2 ≤ C₀ * d * δ) :
    (n * v) ^ 2 + n * δ * (n + d) ≤ (C₀ + 1 + c₀⁻¹) * n * δ * d := by
  have hn' : n ≤ d / c₀ := by
    rw [le_div_iff₀ hc₀]
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hbudget hn.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right hn' d) (mul_nonneg hn.le hδ)
  rw [div_eq_mul_inv] at h₂
  nlinarith only [h₁, h₂]

/-- The independent-row variance scale is at most `3 A²`
already under `N ≤ d` and `1 ≤ Ξ`. -/
theorem vectorHighDimLog_volume {n d v δ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d)
    (hδ : 0 ≤ δ) (hXi : d * δ ≤ n * v^2) :
    (n*v)^2 + n*δ*(n+d) ≤ 3*(n*v)^2 := by
  have h := mul_le_mul_of_nonneg_left hXi hn
  have h' := mul_le_mul_of_nonneg_left hnd (mul_nonneg hn hδ)
  nlinarith only [h,h']

/-- The relative defect is at most `1/C` and the total budget is within a
factor `1 + 1/C` of the multiplicative budget. -/
theorem vectorHighDimLog_budget_comparable {n d v δ C : ℝ} (hn : 0 < n) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hC : 0 < C) (hd : C * (n*v) ≤ d)
    (hXi : d*δ ≤ n*v^2) :
    δ/v ≤ C⁻¹ ∧ n*v ≤ n*(v+δ) ∧ n*(v+δ) ≤ (1+C⁻¹)*(n*v) := by
  have hh : (n*v)*(C*δ) ≤ (n*v)*v := by
    have hm := (mul_le_mul_of_nonneg_right hd hδ).trans hXi
    nlinarith only [hm]
  have hCδ : C*δ ≤ v := (mul_le_mul_iff_right₀ (mul_pos hn hv)).mp hh
  have hδv : δ ≤ v/C := (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hCδ)
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ hv).mpr
    simpa [div_eq_mul_inv, mul_comm] using hδv
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) hn.le
  · have h' := mul_le_mul_of_nonneg_left hδv hn.le
    rw [div_eq_mul_inv] at h'
    nlinarith only [h']

private theorem min_one_mul_le_mul_min_one (x : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    min 1 (k*x) ≤ k*min 1 x := by
  by_cases hx : x ≤ 1
  · rw [min_eq_right hx]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge hx), mul_one]
    exact (min_le_left _ _).trans hk

/-- The independent-row comparison yields the capped
logarithmic intermediate scale in either of the two small regimes. -/
theorem vectorHighDimLog_independent_regimes {d A V Xi : ℝ} (hd : 0 < d)
    (hA : 0 < A) (hV : 0 < V) (hV' : V ≤ 3*A^2)
    (hsmall : Real.log Xi ≤ 2 ∨ A^2/d ≤ 2) :
    d * min 1 (d*(1+Real.log Xi)/A^2) ≤ 9 * (d * min 1 (d/V)) := by
  have hA₂ : 0 < A^2 := sq_pos_of_pos hA
  have hx : 0 ≤ d/V := div_nonneg hd.le hV.le
  have hb : d/A^2 ≤ 3*(d/V) := by
    have h := div_le_div_of_nonneg_left hd.le hV hV'
    have he : d/(3*A^2) = (d/A^2)/3 := by ring
    rw [he] at h
    linarith only [h]
  have hmain : min 1 (d*(1+Real.log Xi)/A^2) ≤ 9*min 1 (d/V) := by
    rcases hsmall with hlog | hdiam
    · have h : d*(1+Real.log Xi)/A^2 ≤ 9*(d/V) := calc
        _ ≤ d*3/A^2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hd.le) hA₂.le
        _ = 3*(d/A^2) := by ring
        _ ≤ _ := by linarith only [hb]
      exact (min_le_min le_rfl h).trans (min_one_mul_le_mul_min_one _ (by norm_num))
    · have hn : 1/2 ≤ d/A^2 := by
        apply (le_div_iff₀ hA₂).mpr
        have h := (div_le_iff₀ hd).mp hdiam
        linarith only [h]
      by_cases hi : d/V ≤ 1
      · rw [min_eq_right hi]
        exact (min_le_left _ _).trans (by linarith only [hb,hn,hx])
      · rw [min_eq_left (le_of_not_ge hi), mul_one]
        exact (min_le_left _ _).trans (by norm_num)
  calc
    _ ≤ d * (9*min 1 (d/V)) := mul_le_mul_of_nonneg_left hmain hd.le
    _ = _ := by ring

private theorem min_normalize_at_square {d A J : ℝ} (hd : 0 < d) (hA₂ : 0 < A^2) :
    d * min J (A^2/d) / A^2 = min 1 (d*J/A^2) := by
  by_cases hJ : J ≤ A^2/d
  · rw [min_eq_left hJ, min_eq_right]
    apply (div_le_one₀ hA₂).mpr
    simpa only [mul_comm] using (le_div_iff₀ hd).mp hJ
  · have hJ' : A^2/d ≤ J := le_of_not_ge hJ
    rw [min_eq_right hJ', min_eq_left]
    · have hA₀ : A ≠ 0 := fun hz => by simp [hz] at hA₂
      field_simp [hA₀]
    · apply (le_div_iff₀ hA₂).mpr
      simpa only [one_mul, mul_one, mul_comm] using (div_le_iff₀ hd).mp hJ'

/-- The logarithmic matching condition suffices at the capped rate. The
matched logarithm may be truncated at `A²/d` because risk saturates at `d`. -/
theorem vectorHighDimLog_match_lower {d A J L c : ℝ} (hd : 0 < d)
    (hA : 0 < A) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hmatch : c * min J (A^2/d) ≤ L) :
    c * (d * min 1 (d*J/A^2)) ≤ d * min 1 (d*L/A^2) := by
  have hA₂ : 0 < A^2 := sq_pos_of_pos hA
  have he := min_normalize_at_square (J := J) hd hA₂
  have h : c * min 1 (d*J/A^2) ≤ min 1 (d*L/A^2) := by
    apply le_min
    · calc
        _ ≤ c*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hc
        _ = c := mul_one _
        _ ≤ _ := hc'
    · rw [← he]
      calc
        _ = d*(c * min J (A^2/d))/A^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmatch hd.le) hA₂.le
  calc
    _ = d * (c * min 1 (d*J/A^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le

/-- Numerical finish of the high-dimensional bound, with the exact dimension cap,
relative logarithm, and total privacy budget from the vector mean rates. -/
theorem vectorHighDimLog_privacy_lower {n d : ℕ} {ε δ c : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hmatch : c * min (vectorMeanPrivacyLog d ε δ) (((n:ℝ)*(Real.exp ε-1))^2/d) ≤
      1 + Real.log ((n:ℝ)*(Real.exp ε-1)^2/((d:ℝ)*δ))) :
    c * ((d:ℝ) * min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/(vectorMeanPrivacyScale n ε δ)^2)) ≤
      (d:ℝ) * min 1 ((d:ℝ)*(1 + Real.log ((n:ℝ)*(Real.exp ε-1)^2/((d:ℝ)*δ))) /
        ((n:ℝ)*(Real.exp ε-1))^2) := by
  let A := (n:ℝ)*(Real.exp ε-1)
  let J := vectorMeanPrivacyLog d ε δ
  let Λ := vectorMeanPrivacyScale n ε δ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hA : 0 < A := mul_pos hn' (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hAΛ : A ≤ Λ := by
    dsimp [A,Λ,vectorMeanPrivacyScale]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) hn'.le
  have hΛ : 0 < Λ := hA.trans_le hAΛ
  have hJ : 0 ≤ J := by
    dsimp [J,vectorMeanPrivacyLog]
    rw [ite_eq_right hδ.ne']
    exact le_min hd'.le (by
      unfold relativeGaussianLog
      linarith only [le_max_left 0 (Real.log ((Real.exp ε-1)/δ))])
  have hnorm : (d:ℝ)*J/Λ^2 ≤ (d:ℝ)*J/A^2 :=
    div_le_div_of_nonneg_left (mul_nonneg hd'.le hJ) (sq_pos_of_pos hA)
      ((sq_le_sq₀ hA.le hΛ.le).mpr hAΛ)
  calc
    _ ≤ c * ((d:ℝ) * min 1 ((d:ℝ)*J/A^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_min le_rfl hnorm) hd'.le) hc
    _ ≤ _ := vectorHighDimLog_match_lower hd' hA hc hc' hmatch

/-- Adding the nonprivate sampling scale to the clipped privacy scale
costs at most a factor two in a uniform lower bound. -/
theorem vectorHighDimLog_combine_sampling {d s p R cₛ cₚ : ℝ} (hd : 0 < d)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hcₛ : 0 ≤ cₛ) (hcₚ : 0 ≤ cₚ)
    (hₛ : cₛ * s ≤ R) (hₚ : cₚ * (d * min 1 (p/d)) ≤ R) :
    (min cₛ cₚ / 2) * min d (s+p) ≤ R := by
  have he : d * min 1 (p/d) = min d p := by
    by_cases h : p ≤ d
    · rw [min_eq_right h, min_eq_right ((div_le_one₀ hd).mpr h)]
      field_simp
    · rw [min_eq_left (le_of_not_ge h), min_eq_left ((one_le_div₀ hd).mpr (le_of_not_ge h)), mul_one]
  rw [he] at hₚ
  have hc : 0 ≤ min cₛ cₚ := le_min hcₛ hcₚ
  have hsp : min d (s+p) ≤ s + min d p := by
    by_cases h : p ≤ d
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hs)
  have hs' := (mul_le_mul_of_nonneg_right (min_le_left cₛ cₚ) hs).trans hₛ
  have hp' := (mul_le_mul_of_nonneg_right (min_le_right cₛ cₚ) (le_min hd.le hp)).trans hₚ
  have hsum := mul_le_mul_of_nonneg_left hsp hc
  nlinarith only [hs',hp',hsum]

/-- The independent-row comparison gives the intermediate logarithmic
scale in both small regimes at the stated budget ratio. -/
theorem vectorHighDimLog_independent_lower {n d v δ : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hv : 0 < v) (hδ : 0 < δ) (hnd : n ≤ d)
    (hXi : 1 ≤ n*v^2/(d*δ))
    (hsmall : Real.log (n*v^2/(d*δ)) ≤ 2 ∨ (n*v)^2/d ≤ 2) :
    d * min 1 (d*(1+Real.log (n*v^2/(d*δ)))/(n*v)^2) ≤
      9 * (d * min 1 (d/((n*v)^2+n*δ*(n+d)))) := by
  have hratio : d*δ ≤ n*v^2 := by
    simpa only [one_mul] using (le_div_iff₀ (mul_pos hd hδ)).mp hXi
  exact vectorHighDimLog_independent_regimes hd (mul_pos hn hv) (by positivity)
    (vectorHighDimLog_volume hn.le hnd hδ.le hratio) hsmall

/-- The large-logarithm replicated-row scale matches the logarithmic
intermediate scale after the diameter cap. -/
theorem vectorHighDimLog_replicated_scale {d A Xi : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hlog : 2 < Real.log Xi) :
    let L := (1/2)*min (Real.log Xi) (A^2/d)
    d^2*L/A^2 = d/2 * min 1 (d*Real.log Xi/A^2) ∧
    d * min 1 (d*(1+Real.log Xi)/A^2) ≤ 3 * (d^2*L/A^2) := by
  let L := (1/2)*min (Real.log Xi) (A^2/d)
  change d^2*L/A^2 = _ ∧ _ ≤ 3*(d^2*L/A^2)
  have hn := min_normalize_at_square (J := Real.log Xi) hd (sq_pos_of_pos hA)
  have hL : d^2*L/A^2 = d/2 * min 1 (d*Real.log Xi/A^2) := by
    rw [← hn]
    dsimp [L]
    ring
  refine ⟨hL,?_⟩
  have hlog' : d*(1+Real.log Xi)/A^2 ≤ (3/2)*(d*Real.log Xi/A^2) := by
    calc
      _ ≤ d*((3/2)*Real.log Xi)/A^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hd.le) (sq_nonneg _)
      _ = _ := by ring
  have hs := (min_le_min (le_refl (1:ℝ)) hlog').trans
    (min_one_mul_le_mul_min_one _ (show (1:ℝ) ≤ 3/2 by norm_num))
  calc
    _ ≤ d*((3/2)*min 1 (d*Real.log Xi/A^2)) := mul_le_mul_of_nonneg_left hs hd.le
    _ = _ := by rw [hL]; ring

/-- The chosen number of replicated rows has the same scale as `A/L` and
fits within the dimension under the high-dimensional hypothesis. -/
theorem vectorHighDimLog_replicated_ceiling {d A Xi C : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hXi : 0 < Xi) (hC : 2 ≤ C) (hdC : C*A ≤ d)
    (hlog : 2 < Real.log Xi) (hsmall : 2 < A^2/d) :
    let L := (1/2)*min (Real.log Xi) (A^2/d)
    let M := ⌈A/L⌉₊
    1 < L ∧ Real.exp L ≤ Xi ∧ 0 < M ∧ A/(M:ℝ) ≤ L ∧ (M:ℝ) ≤ 2*A/L ∧ (M:ℝ) ≤ d := by
  let L := (1/2)*min (Real.log Xi) (A^2/d)
  let M := ⌈A/L⌉₊
  change 1 < L ∧ Real.exp L ≤ Xi ∧ 0 < M ∧ A/(M:ℝ) ≤ L ∧ (M:ℝ) ≤ 2*A/L ∧ (M:ℝ) ≤ d
  have hL : 1 < L := by dsimp [L]; linarith only [lt_min hlog hsmall]
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hLlog : L ≤ Real.log Xi := by
    dsimp [L]
    linarith only [min_le_left (Real.log Xi) (A^2/d),hlog]
  have hexp : Real.exp L ≤ Xi := by
    rw [← Real.exp_log hXi]
    exact Real.exp_le_exp.mpr hLlog
  have hLM : A/L ≤ (M:ℝ) := Nat.le_ceil _
  have hM₀ : (0:ℝ) < M := (div_pos hA hL₀).trans_le hLM
  have hM : 0 < M := by exact_mod_cast hM₀
  have hMul : A ≤ L*(M:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hL₀).mp hLM
  have hcut : 1 ≤ A/L := by
    apply (le_div_iff₀ hL₀).mpr
    rw [one_mul]
    have hd2 : 2*A ≤ d := (mul_le_mul_of_nonneg_right hC hA.le).trans hdC
    have hA2 : A^2/d ≤ A := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hd2 hA.le, sq_nonneg A]
    dsimp [L]
    linarith only [min_le_right (Real.log Xi) (A^2/d),hA2,hA]
  have hM' : (M:ℝ) ≤ 2*A/L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ A/L by positivity)
    dsimp [M]
    linarith only [h,hcut,show 2*A/L = 2*(A/L) by ring]
  have hMd : (M:ℝ) ≤ d := by
    apply hM'.trans
    calc
      _ ≤ 2*A*1 := div_le_of_le_mul₀ hL₀.le (by positivity) (by
        nlinarith only [mul_le_mul_of_nonneg_left hL.le (show 0 ≤ 2*A by positivity)])
      _ ≤ _ := by simpa only [mul_one] using (mul_le_mul_of_nonneg_right hC hA.le).trans hdC
  exact ⟨hL,hexp,hM,(div_le_iff₀ hM₀).mpr hMul,hM',hMd⟩

/-- The small population risk controls latent-center risk at the scale of the
replicated-row comparison. -/
theorem vectorHighDimLog_replicated_centerRisk {d A L M R Rtheta c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hM : 0 < M)
    (hML : A/M ≤ L) (hLd : 2*d*L ≤ A^2)
    (hR : R ≤ c*d^2*L/A^2) (ht : Rtheta ≤ 2*R+2*d/M)
    (hc : 0 ≤ c) (hsmall : c+A/d ≤ 1/48) :
    Rtheta ≤ 2*(c+A/d)*d^2*L/A^2 ∧ Rtheta ≤ d/48 := by
  have hn : d/M ≤ d*L/A := by
    calc
      _ = d/A*(A/M) := by field_simp
      _ ≤ d/A*L := mul_le_mul_of_nonneg_left hML (div_nonneg hd.le hA.le)
      _ = _ := by ring
  have hlim : Rtheta ≤ 2*(c+A/d)*d^2*L/A^2 := calc
    _ ≤ 2*R+2*d/M := ht
    _ = 2*R+2*(d/M) := by ring
    _ ≤ 2*(c*d^2*L/A^2)+2*(d*L/A) := add_le_add
      (mul_le_mul_of_nonneg_left hR (by norm_num)) (mul_le_mul_of_nonneg_left hn (by norm_num))
    _ = _ := by field_simp
  have hscale : d^2*L/A^2 ≤ d/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hLd hd.le]
  have hco : 0 ≤ 2*(c+A/d) := mul_nonneg (by norm_num) (add_nonneg hc (div_nonneg hA.le hd.le))
  refine ⟨hlim,hlim.trans ?_⟩
  calc
    _ = (2*(c+A/d))*(d^2*L/A^2) := by ring
    _ ≤ (2*(c+A/d))*(d/2) := mul_le_mul_of_nonneg_left hscale hco
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsmall hd.le]

/-- At the selected replication scale the mean edit defect is at most
`A/d`, so its contribution has the same scale as the other score terms. -/
theorem vectorHighDimLog_replicated_defect {d A L M Xi ρ b : ℝ} (hd : 0 < d)
    (hA : 0 < A) (hXi : 0 < Xi) (hρ : 0 ≤ ρ)
    (hML : A/M ≤ L) (he : Real.exp L ≤ Xi) (hratio : (d/A)*ρ = 1/Xi)
    (hb : b ≤ ρ*Real.exp (A/M)) : b ≤ A/d := by
  have ht : ρ*Xi=A/d := by
    have h := congrArg (fun x : ℝ => x*(A/d)*Xi) hratio
    ring_nf at h
    field_simp [hA.ne',hd.ne',hXi.ne'] at h
    exact (eq_div_iff hd.ne').mpr (by linarith only [h, show ρ*Xi*d=d*ρ*Xi by ring])
  calc
    _ ≤ ρ*Real.exp (A/M) := hb
    _ ≤ ρ*Xi := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hML).trans he) hρ
    _ = _ := ht

/-- The three replicated-row score contributions are jointly bounded by a
constant times `d sqrt G`, where `G` is the small normalized risk and bias. -/
theorem vectorHighDimLog_replicated_split {d A L M Rtheta G b Ct Ca Cd Cu : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hL : 1 ≤ L) (hM₀ : 0 ≤ M)
    (hM : M ≤ 2*A/L) (hMd : M ≤ d) (hML : A/M ≤ L)
    (ht : 0 ≤ Rtheta) (hG : 0 ≤ G) (hb : 0 ≤ b) (hb' : b ≤ A/d)
    (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd) (hCu : 0 ≤ Cu)
    (hThreshold : Ca+1 ≤ Cu^2/4)
    (ht' : Rtheta ≤ 2*G*d^2*L/A^2) :
    let u := Cu*Real.sqrt L
    M*u*Real.sqrt Rtheta
      + Ct*M*Real.sqrt Rtheta*Real.exp (Ca*A/M-u^2/4)
      + Cd*Real.sqrt (Rtheta*M*(M+d)*b)
    ≤ (4*Cu+4*Ct+3*Cd)*d*Real.sqrt G := by
  let u := Cu*Real.sqrt L
  change M*u*Real.sqrt Rtheta
    + Ct*M*Real.sqrt Rtheta*Real.exp (Ca*A/M-u^2/4)
    + Cd*Real.sqrt (Rtheta*M*(M+d)*b) ≤ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLq := Real.sq_sqrt hL₀.le
  have hGq := Real.sq_sqrt hG
  let h := 2*(d/A)*Real.sqrt G*Real.sqrt L
  have hq : h^2 = 4*G*d^2*L/A^2 := by
    dsimp [h]
    rw [mul_pow,mul_pow,mul_pow,hLq,hGq]
    ring
  have hh : Real.sqrt Rtheta ≤ h := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by dsimp [h]; positivity)).mp
    rw [Real.sq_sqrt ht,hq]
    exact ht'.trans (by
      have hbase : 0 ≤ G*d^2*L/A^2 := by positivity
      linarith only [hbase, show 2*G*d^2*L/A^2 = 2*(G*d^2*L/A^2) by ring,
        show 4*G*d^2*L/A^2 = 4*(G*d^2*L/A^2) by ring])
  have h₁ : M*u*Real.sqrt Rtheta ≤ 4*Cu*d*Real.sqrt G := by
    calc
      _ ≤ ((2*A/L)*u)*h := mul_le_mul
        (mul_le_mul_of_nonneg_right hM (by dsimp [u]; positivity)) hh (Real.sqrt_nonneg _)
        (by dsimp [u]; positivity)
      _ = _ := by
        dsimp [u,h]
        field_simp
        rw [hLq]
        ring
  have hExp : Real.exp (Ca*A/M-u^2/4) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hML hCa
    have hu : u^2/4 = Cu^2*L/4 := by dsimp [u]; rw [mul_pow,hLq]
    apply Real.exp_le_one_iff.mpr
    rw [hu, show Ca*A/M=Ca*(A/M) by ring, show Cu^2*L/4=(Cu^2/4)*L by ring]
    have hc : Ca ≤ Cu^2/4 := by linarith only [hThreshold]
    exact sub_nonpos.mpr (hm.trans (mul_le_mul_of_nonneg_right hc hL₀.le))
  have hSqrtL : Real.sqrt L ≤ L := by
    have h := Real.sqrt_le_sqrt (show L ≤ L^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hL₀.le])
    rwa [Real.sqrt_sq hL₀.le] at h
  have h₂ : Ct*M*Real.sqrt Rtheta*Real.exp (Ca*A/M-u^2/4) ≤ 4*Ct*d*Real.sqrt G := by
    calc
      _ ≤ Ct*M*Real.sqrt Rtheta*1 :=
        mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg hCt hM₀) (Real.sqrt_nonneg _))
      _ ≤ Ct*(2*A/L)*h := by
        rw [mul_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM hCt) hh (Real.sqrt_nonneg _) (by positivity)
      _ ≤ Ct*(2*A/L)*(2*(d/A)*Real.sqrt G*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hSqrtL (by positivity)
      _ = _ := by field_simp; ring
  have hd₂ : Rtheta*M*(M+d)*b ≤ 8*G*d^2 := calc
    _ ≤ (2*G*d^2*L/A^2)*(2*A/L)*(2*d)*(A/d) := by
      gcongr
      linarith only [hMd]
    _ = _ := by field_simp; ring
  have hsq : (3*d*Real.sqrt G)^2 = 9*G*d^2 := by rw [mul_pow,hGq]; ring
  have h₃ : Cd*Real.sqrt (Rtheta*M*(M+d)*b) ≤ 3*Cd*d*Real.sqrt G := by
    have hh' : Real.sqrt (Rtheta*M*(M+d)*b) ≤ 3*d*Real.sqrt G := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), hsq]
      exact hd₂.trans (by nlinarith only [mul_nonneg hG (sq_nonneg d)])
    have hmul := mul_le_mul_of_nonneg_left hh' hCd
    nlinarith only [hmul]
  linarith only [h₁,h₂,h₃,show (4*Cu+4*Ct+3*Cd)*d*Real.sqrt G =
      4*Cu*d*Real.sqrt G+4*Ct*d*Real.sqrt G+3*Cd*d*Real.sqrt G by ring]

/-- The two numerical smallness requirements can be met simultaneously by
choosing a universal risk fraction and a large enough dimension constant. -/
theorem vectorHighDimLog_replicated_small_constants {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > (0:ℝ), ∃ C : ℝ, 2 ≤ C ∧
      ∀ {d A : ℝ}, 0 < d → 0 < A → C*A ≤ d →
        c+A/d ≤ 1/48 ∧ K*Real.sqrt (c+A/d) < 1/12 := by
  let r := 1/(24*(K+1))
  let b := min (1/48:ℝ) (r^2)
  let c := b/2
  let C := max 2 c⁻¹
  have hK' : 0 < K+1 := by linarith only [hK]
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 < b := lt_min (by norm_num) (sq_pos_of_pos hr)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 2 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := (show (0:ℝ) < 2 by norm_num).trans_le hC
  refine ⟨c,hc,C,hC,?_⟩
  intro d A hd hA hdC
  have hAd : A/d ≤ 1/C := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ = (C*A)/C := by field_simp
      _ ≤ d/C := div_le_div_of_nonneg_right hdC hC₀.le
      _ = _ := by ring
  have hInv : 1/C ≤ c := by
    have hh : c⁻¹ ≤ C := le_max_right _ _
    simpa only [one_div, inv_inv] using inv_le_inv₀ hC₀ (inv_pos.mpr hc) |>.mpr hh
  have hG : c+A/d ≤ b := by
    have hh := hAd.trans hInv
    dsimp [c] at hh ⊢
    linarith only [hh]
  have hG₀ : 0 ≤ c+A/d := add_nonneg hc.le (div_nonneg hA.le hd.le)
  have hG' : Real.sqrt (c+A/d) ≤ r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).mp
    rw [Real.sq_sqrt hG₀]
    exact hG.trans (min_le_right _ _)
  refine ⟨hG.trans (min_le_left _ _),?_⟩
  calc
    _ ≤ K*r := mul_le_mul_of_nonneg_left hG' hK
    _ ≤ (K+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ = 1/24 := by dsimp [r]; field_simp
    _ < _ := by norm_num

/-- The large-logarithm lower bound follows from the numerical form of
the three score estimates and the shared-score inequality. -/
theorem vectorHighDimLog_replicated_contradiction {d A L M R Rtheta b Ct Ca Cd Cu c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hL : 1 ≤ L) (hM₀ : 0 < M)
    (hM : M ≤ 2*A/L) (hMd : M ≤ d) (hML : A/M ≤ L) (hLd : 2*d*L ≤ A^2)
    (ht : 0 ≤ Rtheta) (hRc : Rtheta ≤ 2*R+2*d/M)
    (hb : 0 ≤ b) (hb' : b ≤ A/d)
    (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd) (hCu : 0 ≤ Cu)
    (hThreshold : Ca+1 ≤ Cu^2/4) (hc : 0 ≤ c)
    (hsmall : c+A/d ≤ 1/48)
    (hcoeff : (4*Cu+4*Ct+3*Cd)*Real.sqrt (c+A/d) < 1/12)
    (hscore : Rtheta ≤ d/48 →
      let u := Cu*Real.sqrt L
      d/12 ≤ M*u*Real.sqrt Rtheta
        + Ct*M*Real.sqrt Rtheta*Real.exp (Ca*A/M-u^2/4)
        + Cd*Real.sqrt (Rtheta*M*(M+d)*b)) :
    c*d^2*L/A^2 < R := by
  by_contra! hR
  obtain ⟨hsmallR,hsmallR'⟩ := vectorHighDimLog_replicated_centerRisk hd hA hM₀ hML hLd hR hRc hc hsmall
  have hu := vectorHighDimLog_replicated_split hd hA hL hM₀.le hM hMd hML ht
    (add_nonneg hc (div_nonneg hA.le hd.le)) hb hb' hCt hCa hCd hCu hThreshold hsmallR
  apply (not_lt_of_ge ((hscore hsmallR').trans hu))
  calc
    _ = ((4*Cu+4*Ct+3*Cd)*Real.sqrt (c+A/d))*d := by ring
    _ < (1/12)*d := mul_lt_mul_of_pos_right hcoeff hd
    _ = _ := by ring

end FormalDP
end
