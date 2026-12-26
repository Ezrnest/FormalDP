import FormalDP.Papers.FiniteSample.VectorPackingRate
import FormalDP.Papers.FiniteSample.VectorScoreRates
import FormalDP.Papers.FiniteSample.VectorCoordinateReplication
import FormalDP.Papers.FiniteSample.VectorPureRate
import FormalDP.Papers.FiniteSample.VectorReplicatedRate

/-! Dimension selection and logarithm comparison for the meaningful-defect regime. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

private theorem meaningfulPrivacyLog_nonneg (d : ℕ) (ε δ : ℝ) :
    0 ≤ vectorMeanPrivacyLog d ε δ := by
  unfold vectorMeanPrivacyLog
  split
  · positivity
  · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)

private theorem meaningfulPrivacyLog_one_le (d : ℕ) (hd : 0 < d) (ε δ : ℝ) :
    1 ≤ vectorMeanPrivacyLog d ε δ := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold vectorMeanPrivacyLog
  split
  · exact hD
  · refine le_min hD ?_
    unfold relativeGaussianLog
    linarith only [le_max_left 0 (Real.log ((Real.exp ε-1)/δ))]

/-- The dimension cap in the logarithm scales with a lower dimension fraction. -/
theorem vectorMeanPrivacyLog_ge_dimension_fraction (d s : ℕ) {ε δ k : ℝ}
    (hk : 0 ≤ k) (hk₁ : k ≤ 1) (hs : k*(d:ℝ) ≤ s) :
    k*vectorMeanPrivacyLog d ε δ ≤ vectorMeanPrivacyLog s ε δ := by
  by_cases hδ : δ=0
  · simpa [vectorMeanPrivacyLog,hδ] using hs
  · simp only [vectorMeanPrivacyLog,ite_eq_right hδ]
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans hs
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hk).trans
        (mul_le_of_le_one_left (by unfold relativeGaussianLog; positivity) hk₁)

/-- Choose an integral dimension below the packing budget while retaining a
fixed fraction of the original dimension whenever that dimension is at most
a constant multiple of the budget. -/
theorem vectorMeaningful_near_dimension {d : ℕ} {Λ C : ℝ} (hΛ : 1 ≤ Λ) (hC : 1 ≤ C)
    (hΛd : Λ ≤ d) (hdC : (d:ℝ) ≤ C*Λ) :
    let s := ⌊Λ⌋₊
    0 < s ∧ s ≤ d ∧ (s:ℝ) ≤ Λ ∧ (d:ℝ)/(2*C) ≤ s := by
  let s := ⌊Λ⌋₊
  have hΛ₀ : 0 ≤ Λ := by linarith only [hΛ]
  have hs₁ : 1 ≤ s := Nat.le_floor (by simpa using hΛ)
  have hsΛ : (s:ℝ) ≤ Λ := Nat.floor_le hΛ₀
  have hsd : s ≤ d := by exact_mod_cast hsΛ.trans hΛd
  have hs₁' : (1:ℝ) ≤ s := by exact_mod_cast hs₁
  have hΛ' : Λ/2 ≤ (s:ℝ) := by linarith only [Nat.lt_floor_add_one Λ, hs₁']
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have h := (div_le_div_of_nonneg_right hdC (show 0 ≤ 2*C by positivity))
  have he : C*Λ/(2*C) = Λ/2 := by field_simp
  rw [he] at h
  exact ⟨hs₁,hsd,hsΛ,h.trans hΛ'⟩

/-- Reducing dimension by at most a fixed factor controls both the
nonprivate and logarithmic parts of the normalized target rate. -/
theorem vectorMeaningful_near_scale {d s n : ℕ} {ε δ k : ℝ}
    (hk : 0 ≤ k) (hk₁ : k ≤ 1) (hs : k*(d:ℝ) ≤ s) :
    let Λ := vectorMeanPrivacyScale n ε δ
    k^2*min 1 (1/(n:ℝ)+(d:ℝ)*vectorMeanPrivacyLog d ε δ/Λ^2) ≤
      min 1 (1/(n:ℝ)+(s:ℝ)*vectorMeanPrivacyLog s ε δ/Λ^2) := by
  let Λ := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let J' := vectorMeanPrivacyLog s ε δ
  have hJ : 0 ≤ J := meaningfulPrivacyLog_nonneg _ _ _
  have hlog : k*J ≤ J' := vectorMeanPrivacyLog_ge_dimension_fraction d s hk hk₁ hs
  have hk₂ : k^2 ≤ 1 := (sq_le_sq₀ hk (by norm_num)).mpr hk₁ |>.trans_eq (by norm_num)
  change k^2*min 1 (1/(n:ℝ)+(d:ℝ)*J/Λ^2) ≤ min 1 (1/(n:ℝ)+(s:ℝ)*J'/Λ^2)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans
      (by simpa only [mul_one] using hk₂)
  · calc
      _ ≤ k^2*(1/(n:ℝ)+(d:ℝ)*J/Λ^2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ = k^2*(1/(n:ℝ)) + ((k*(d:ℝ))*(k*J))/Λ^2 := by ring
      _ ≤ _ := add_le_add (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₂ (show 0 ≤ 1/(n:ℝ) by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul hs hlog (mul_nonneg hk hJ) (by positivity)) (sq_nonneg _))

/-- This fixed choice of the meaningful-defect constant gives a log gap of
three and reserves an `ω/(1+ω)` fraction for matching. -/
theorem vectorMeaningfulDefect_log_gap {d A q ω s : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hq : 0 < q) (hω : 0 < ω)
    (hs : 0 < s) (hsd : s ≤ d) (hsA : s ≤ A^2)
    (hsmall : q ≤ Real.exp (-3*(1+ω))*(1+min (Real.sqrt d) A)^(-(1+ω))) :
    let L := -Real.log q
    3 ≤ L ∧ q ≤ 1 ∧
      3 + (ω/(1+ω))*L ≤ Real.log (A/(s*q)) := by
  let H := min (Real.sqrt d) A
  let L := -Real.log q
  let α := ω/(1+ω)
  have hH : 0 ≤ H := le_min (Real.sqrt_nonneg _) hA.le
  have hB : 0 < 1+H := by linarith only [hH]
  have hω' : 0 < 1+ω := by linarith only [hω]
  have hcomp : s/A ≤ H := by
    apply le_min
    · by_cases hh : Real.sqrt d ≤ A
      · apply (div_le_iff₀ hA).mpr
        have hd₀ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg d)
        rw [← pow_two,Real.sq_sqrt hd.le] at hd₀
        exact hsd.trans hd₀
      · apply (div_le_iff₀ hA).mpr
        have h := mul_le_mul_of_nonneg_right (le_of_not_ge hh) hA.le
        exact hsA.trans (by simpa only [pow_two,mul_comm] using h)
    · apply (div_le_iff₀ hA).mpr
      simpa only [pow_two] using hsA
  have hlogs : Real.log (s/A) ≤ Real.log (1+H) :=
    Real.log_le_log (div_pos hs hA) (by linarith only [hcomp])
  have hb : (1+ω)*(3+Real.log (1+H)) ≤ L := by
    have he := Real.log_le_log hq hsmall
    change Real.log q ≤ Real.log (Real.exp (-3*(1+ω))*(1+H)^(-(1+ω))) at he
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hB _).ne',
      Real.log_exp, Real.log_rpow hB] at he
    dsimp [L]
    linarith only [he,show (1+ω)*(3+Real.log (1+H)) =
      3*(1+ω)+(1+ω)*Real.log (1+H) by ring,
      show -(1+ω)*Real.log (1+H) = -((1+ω)*Real.log (1+H)) by ring]
  have hlogH : 0 ≤ Real.log (1+H) := Real.log_nonneg (by linarith only [hH])
  have hL : 3 ≤ L := calc
    _ ≤ (1+ω)*3 := by linarith only [hω]
    _ ≤ (1+ω)*(3+Real.log (1+H)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogH]) hω'.le
    _ ≤ _ := hb
  have hq₁ : q ≤ 1 := (Real.log_nonpos_iff hq.le).mp (by dsimp [L] at hL; linarith only [hL])
  have hh : 3+Real.log (1+H) ≤ L/(1+ω) := by
    apply (le_div_iff₀ hω').mpr
    simpa only [mul_comm] using hb
  have hden : 3+Real.log (s/A) ≤ L/(1+ω) := by linarith only [hh,hlogs]
  have hLog : Real.log (A/(s*q)) = L-Real.log (s/A) := by
    rw [Real.log_div hA.ne' (mul_pos hs hq).ne', Real.log_mul hs.ne' hq.ne',
      Real.log_div hs.ne' hA.ne']
    dsimp [L]
    ring
  have hal : L - L/(1+ω) = α*L := by dsimp [α]; field_simp; ring
  refine ⟨hL,hq₁,?_⟩
  rw [hLog,← hal]
  linarith only [hden]

/-- The large branch uses a subdimension with room for the replicated row
count, and either retains the whole dimension or stays within a constant
factor of the capped-radius privacy threshold. -/
theorem vectorMeaningful_far_dimension {d : ℕ} {A C : ℝ} (hC : 2 ≤ C)
    (hA : 8*C ≤ A) (hd : C*A ≤ d) :
    let s := min d ⌊A^2/4⌋₊
    0 < s ∧ s ≤ d ∧ C*A ≤ (s:ℝ) ∧ (s:ℝ) ≤ A^2/4 ∧
      (s=d ∨ A^2/8 ≤ (s:ℝ)) := by
  let x := A^2/4
  let s := min d ⌊x⌋₊
  have hA₀ : 0 < A := by linarith only [hA,hC]
  have hCA : 1 ≤ C*A := by
    have hA₁ : 1 ≤ A := by linarith only [hA,hC]
    nlinarith only [hA₁,hC,mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hA₁)]
  have h₂CA : 2*(C*A) ≤ x := by
    dsimp [x]
    nlinarith only [mul_le_mul_of_nonneg_right hA hA₀.le]
  have hfloor : C*A ≤ (⌊x⌋₊:ℝ) := by linarith only [h₂CA,hCA,Nat.lt_floor_add_one x]
  have hfloor' : x/2 ≤ (⌊x⌋₊:ℝ) := by linarith only [h₂CA,hCA,Nat.lt_floor_add_one x]
  have hs : (s:ℝ) = min (d:ℝ) (⌊x⌋₊:ℝ) := by dsimp [s]; exact Nat.cast_min _ _
  have h0 : C*A ≤ (s:ℝ) := by rw [hs]; exact le_min hd hfloor
  have hs0 : 0 < s := by exact_mod_cast (show (0:ℝ) < (s:ℝ) by linarith only [h0,hCA])
  have hsd : s ≤ d := min_le_left _ _
  have hsx : (s:ℝ) ≤ x := by rw [hs]; exact (min_le_right _ _).trans (Nat.floor_le (by dsimp [x]; positivity))
  refine ⟨hs0,hsd,h0,hsx,?_⟩
  by_cases hh : d ≤ ⌊x⌋₊
  · exact Or.inl (min_eq_left hh)
  · right
    change A^2/8 ≤ (min d ⌊x⌋₊:ℕ)
    rw [min_eq_right (Nat.le_of_not_ge hh)]
    dsimp [x] at hfloor'
    linarith only [hfloor']

/-- The far subdimension retains a constant fraction of the original
privacy rate even when the selected dimension saturates at order `A²`. -/
theorem vectorMeaningful_far_scale {d s n : ℕ} {ε δ A : ℝ}
    (hs : 0 < s) (hA : 0 < A)
    (hΛ : 0 < vectorMeanPrivacyScale n ε δ) (hΛ' : vectorMeanPrivacyScale n ε δ ≤ 2*A)
    (hsel : s=d ∨ A^2/8 ≤ (s:ℝ)) :
    (1/32)*min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/(vectorMeanPrivacyScale n ε δ)^2) ≤
      min 1 ((s:ℝ)*vectorMeanPrivacyLog s ε δ/(vectorMeanPrivacyScale n ε δ)^2) := by
  let Λ := vectorMeanPrivacyScale n ε δ
  let r := min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/Λ^2)
  let r' := min 1 ((s:ℝ)*vectorMeanPrivacyLog s ε δ/Λ^2)
  have hr : 0 ≤ r := le_min (by norm_num) (div_nonneg
    (mul_nonneg (by positivity) (meaningfulPrivacyLog_nonneg d ε δ)) (sq_nonneg _))
  change (1/32)*r ≤ r'
  rcases hsel with rfl | hsel
  · exact mul_le_of_le_one_left hr (by norm_num)
  · have hL2 := (sq_le_sq₀ hΛ.le (show 0 ≤ 2*A by positivity)).mpr hΛ'
    have hJs : (1:ℝ) ≤ vectorMeanPrivacyLog s ε δ := meaningfulPrivacyLog_one_le _ hs _ _
    have hS : 0 ≤ (s:ℝ) := by positivity
    have hT : 1/32 ≤ ((s:ℝ)*vectorMeanPrivacyLog s ε δ)/Λ^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hΛ)).mpr
      have hS' := mul_le_mul_of_nonneg_left hJs hS
      nlinarith only [hS',hL2,hsel]
    calc
      _ ≤ (1/32:ℝ)*1 := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) _) (by norm_num)
      _ = 1/32 := mul_one _
      _ ≤ _ := le_min (by norm_num) hT

/-- Reduce meaningful positive additive defects to the large replicated
privacy bound, with no restriction on the original relation of `d` and `N`. -/
theorem vectorSignMinimaxRisk_meaningful_privacy_of_replicated
    (hHigh :
      ∃ c > (0:ℝ), ∃ C : ℝ, 2 ≤ C ∧
        ∀ (d n : ℕ) {ε δ : ℝ}, 0 < d → 0 < n → 0 < ε → ε ≤ 1 → 0 < δ →
        let A := (n:ℝ)*(Real.exp ε-1)
        let Xi := (n:ℝ)*(Real.exp ε-1)^2/((d:ℝ)*δ)
        C*A ≤ d → 2 < Real.log Xi → 2 < A^2/(d:ℝ) →
        ENNReal.ofReal (c*((d:ℝ)*min 1 ((d:ℝ)*(1+Real.log Xi)/A^2))) ≤
          vectorSignMinimaxRisk d n ε δ) :
    ∀ ω : ℝ, 0 < ω → ∃ c : ℝ, 0 < c ∧
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 →
      δ/(Real.exp ε-1) ≤ Real.exp (-3*(1+ω)) *
        (1+min (Real.sqrt (d:ℝ)) ((n:ℝ)*(Real.exp ε-1)))^(-(1+ω)) →
      ENNReal.ofReal (c*((d:ℝ)*min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/
        (vectorMeanPrivacyScale n ε δ)^2))) ≤ vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨cHigh,hcHigh,C,hC,hHigh⟩ := hHigh
  intro ω hω
  let α := ω/(1+ω)
  let k := 1/(2*C)
  let K : ℝ := 384000000000000
  let cSmall := 1/(64*(16*C)^2)
  let cNear := k^2/(2*K)
  let cFar := cHigh*α/64
  let c := min (1/K) (min cSmall (min cNear cFar))
  have hC₀ : 0 < C := (by norm_num : (0:ℝ) < 2).trans_le hC
  have hK : 0 < K := by norm_num [K]
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := (div_le_one₀ (by linarith only [hω])).mpr (by linarith)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith only [hC])
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hcK : c ≤ 1/K := min_le_left _ _
  have hcSmall : c ≤ cSmall := (min_le_right _ _).trans (min_le_left _ _)
  have hcNear : c ≤ cNear := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcFar : c ≤ cFar := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,hc,?_⟩
  intro d n hd hn ε δ hε hε₁ hδ hδ₁ hsmall
  let A := (n:ℝ)*(Real.exp ε-1)
  let Λ := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let r := min 1 ((d:ℝ)*J/Λ^2)
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hD₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < Real.exp ε-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hA : 0 < A := mul_pos hN hv
  have hAΛ : A ≤ Λ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) hN.le
  have hΛ := hA.trans_le hAΛ
  have hJ : 0 ≤ J := meaningfulPrivacyLog_nonneg d ε δ
  have hr : 0 ≤ r := le_min (by norm_num) (div_nonneg (mul_nonneg hD.le hJ) (sq_nonneg _))
  have hr₁ : r ≤ 1 := min_le_left _ _
  change ENNReal.ofReal (c*((d:ℝ)*r)) ≤ _
  by_cases hzero : δ=0
  · subst δ
    have hp := (vectorMinimaxRisk_pure_rate d n hd hn hε hε₁).1.1
    apply (ENNReal.ofReal_le_ofReal ?_).trans hp
    have hcr : c ≤ 1/32768 := hcK.trans (by norm_num [K])
    have he : r = min 1 ((d:ℝ)^2/Λ^2) := by
      unfold r J
      simp [vectorMeanPrivacyLog,pow_two]
    rw [he]
    change _ ≤ (d:ℝ) * min 1 (1/(n:ℝ) + (d:ℝ)^2/Λ^2)/32768
    calc
      _ ≤ (1/32768)*((d:ℝ)*min 1 ((d:ℝ)^2/Λ^2)) := mul_le_mul_of_nonneg_right hcr
        (by exact mul_nonneg hD.le (le_min (by norm_num) (by positivity)))
      _ ≤ (1/32768)*((d:ℝ)*min 1 (1/(n:ℝ)+(d:ℝ)^2/Λ^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (le_add_of_nonneg_left (by positivity))) hD.le
      _ = _ := by ring
  have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hzero)
  let q := δ/(Real.exp ε-1)
  have hq : 0 < q := div_pos hδp hv
  have hq₁ : q ≤ 1 := by
    let s := min (d:ℝ) (A^2)
    exact (vectorMeaningfulDefect_log_gap hD hA hq hω
      (lt_min hD (sq_pos_of_pos hA)) (min_le_left (d:ℝ) (A^2)) (min_le_right (d:ℝ) (A^2)) hsmall).2.1
  have hΛ₂ : Λ ≤ 2*A := by
    have he := (div_le_one₀ hv).mp hq₁
    dsimp [Λ,A,vectorMeanPrivacyScale]
    nlinarith only [mul_le_mul_of_nonneg_left he hN.le]
  by_cases hdΛ : (d:ℝ) ≤ Λ
  · apply (ENNReal.ofReal_le_ofReal ?_).trans
      (vectorMinimaxRisk_logRate_of_dimension_le d n hd hn hε.le hε₁ hδ hδ₁ hdΛ).1.1
    change c*((d:ℝ)*r) ≤ (d:ℝ)*min 1 (1/(n:ℝ)+(d:ℝ)*J/Λ^2)/K
    calc
      _ ≤ (1/K)*((d:ℝ)*r) := mul_le_mul_of_nonneg_right hcK (mul_nonneg hD.le hr)
      _ ≤ (1/K)*((d:ℝ)*min 1 (1/(n:ℝ)+(d:ℝ)*J/Λ^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (min_le_min le_rfl (le_add_of_nonneg_left (by positivity))) hD.le) (by positivity)
      _ = _ := by ring
  by_cases hAsmall : A ≤ 8*C
  · have hs : max 1 Λ ≤ 16*C := max_le (by linarith only [hC]) (by linarith only [hΛ₂,hAsmall])
    have hmax : 0 < max 1 Λ := zero_lt_one.trans_le (le_max_left _ _)
    apply (ENNReal.ofReal_le_ofReal ?_).trans (vectorMinimaxRisk_transport_lower d n hd hε.le hδ).1
    change _ ≤ (d:ℝ)/(64*(max 1 Λ)^2)
    calc
      _ ≤ cSmall*((d:ℝ)*r) := mul_le_mul_of_nonneg_right hcSmall (mul_nonneg hD.le hr)
      _ ≤ cSmall*((d:ℝ)*1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₁ hD.le)
        (by positivity)
      _ = (d:ℝ)/(64*(16*C)^2) := by dsimp [cSmall]; ring
      _ ≤ _ := div_le_div_of_nonneg_left hD.le (by positivity)
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hmax.le (by positivity)).mpr hs) (by norm_num))
  have hAbig : 8*C ≤ A := le_of_not_ge hAsmall
  by_cases hdC : (d:ℝ) ≤ C*A
  · let s := ⌊Λ⌋₊
    have hΛ₁ : 1 ≤ Λ := by linarith only [hC,hAbig,hAΛ]
    have hdC' : (d:ℝ) ≤ C*Λ := hdC.trans (mul_le_mul_of_nonneg_left hAΛ hC₀.le)
    obtain ⟨hs,hsd,hsΛ,hsC⟩ := vectorMeaningful_near_dimension hΛ₁
      (by linarith only [hC]) (le_of_not_ge hdΛ) hdC'
    have hfrac : k*(d:ℝ) ≤ s := calc
      _ = (d:ℝ)/(2*C) := by dsimp [k]; ring
      _ ≤ _ := hsC
    have hra : r ≤ min 1 (1/(n:ℝ)+(d:ℝ)*J/Λ^2) :=
      min_le_min le_rfl (le_add_of_nonneg_left (by positivity))
    have hsa := (mul_le_mul_of_nonneg_left hra (sq_nonneg k)).trans (vectorMeaningful_near_scale hk.le hk₁ hfrac)
    let rS := k^2*r/K
    have hrS : 0 ≤ rS := by dsimp [rS]; positivity
    have hRs : ENNReal.ofReal ((s:ℝ)*rS) ≤ vectorSignMinimaxRisk s n ε δ := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans
        (vectorMinimaxRisk_logRate_of_dimension_le s n hs hn hε.le hε₁ hδ hδ₁ hsΛ).1.1
      change _ ≤ (s:ℝ)*min 1 (1/(n:ℝ)+(s:ℝ)*vectorMeanPrivacyLog s ε δ/Λ^2)/K
      calc
        _ = (s:ℝ)*(k^2*r)/K := by dsimp [rS]; ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsa (Nat.cast_nonneg s)) hK.le
    apply (ENNReal.ofReal_le_ofReal ?_).trans
      (vectorSignMinimaxRisk_proportional_lower_of_le_dimension d s n hs hsd hε.le hδ hrS hRs)
    calc
      _ ≤ cNear*((d:ℝ)*r) := mul_le_mul_of_nonneg_right hcNear (mul_nonneg hD.le hr)
      _ = (d:ℝ)*rS/2 := by dsimp [cNear,rS]; ring
  · let s := min d ⌊A^2/4⌋₊
    obtain ⟨hs,hsd,hCA,hsA,hsel⟩ := vectorMeaningful_far_dimension hC hAbig (le_of_not_ge hdC)
    have hS : (0:ℝ) < s := by exact_mod_cast hs
    have hsA' : (s:ℝ) ≤ A^2 := by nlinarith only [hsA,sq_nonneg A]
    have hsd' : (s:ℝ) ≤ d := by exact_mod_cast hsd
    let Ξ := (n:ℝ)*(Real.exp ε-1)^2/((s:ℝ)*δ)
    let L := -Real.log q
    have he : A/((s:ℝ)*q) = Ξ := by
      dsimp [A,q,Ξ]
      field_simp
    obtain ⟨hL,_,hgap⟩ := vectorMeaningfulDefect_log_gap hD hA hq hω hS hsd' hsA' hsmall
    rw [he] at hgap
    have hXi : 2 < Real.log Ξ := by
      have h := mul_nonneg hα.le (show 0 ≤ L by linarith only [hL])
      linarith only [hgap,h]
    have hAdiv : 2 < A^2/(s:ℝ) := by
      apply (lt_div_iff₀ hS).mpr
      nlinarith only [hsA, sq_pos_of_pos hA]
    have hLog : Real.log ((Real.exp ε-1)/δ) = L := by
      dsimp [L,q]
      rw [Real.log_div hv.ne' hδp.ne',Real.log_div hδp.ne' hv.ne']
      ring
    have hmatch : α*min (vectorMeanPrivacyLog s ε δ) (A^2/(s:ℝ)) ≤ 1+Real.log Ξ := by
      have hLs : vectorMeanPrivacyLog s ε δ ≤ 1+L := by
        unfold vectorMeanPrivacyLog relativeGaussianLog
        rw [ite_eq_right hzero,hLog,max_eq_right (show 0 ≤ L by linarith only [hL])]
        exact min_le_right _ _
      calc
        _ ≤ α*(1+L) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hLs) hα.le
        _ ≤ _ := by linarith only [hα₁,hgap,show α*(1+L)=α+α*L by ring]
    have hhigh := hHigh s n hs hn hε hε₁ hδp hCA hXi hAdiv
    have hmatch' := vectorHighDimLog_privacy_lower hn hs hε hδp hα.le hα₁ hmatch
    let rS := cHigh*α*(r/32)
    have hrS : 0 ≤ rS := by dsimp [rS]; positivity
    have hRs : ENNReal.ofReal ((s:ℝ)*rS) ≤ vectorSignMinimaxRisk s n ε δ := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans hhigh
      have hs₀ : r/32 ≤ min 1 ((s:ℝ)*vectorMeanPrivacyLog s ε δ/Λ^2) := calc
        _ = (1/32)*r := by ring
        _ ≤ _ := vectorMeaningful_far_scale hs hA hΛ hΛ₂ hsel
      calc
        _ = cHigh*(α*((s:ℝ)*(r/32))) := by dsimp [rS]; ring
        _ ≤ cHigh*(α*((s:ℝ)*min 1 ((s:ℝ)*vectorMeanPrivacyLog s ε δ/Λ^2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₀ hS.le) hα.le)
            hcHigh.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hmatch' hcHigh.le
    apply (ENNReal.ofReal_le_ofReal ?_).trans
      (vectorSignMinimaxRisk_proportional_lower_of_le_dimension d s n hs hsd hε.le hδ hrS hRs)
    calc
      _ ≤ cFar*((d:ℝ)*r) := mul_le_mul_of_nonneg_right hcFar (mul_nonneg hD.le hr)
      _ = (d:ℝ)*rS/2 := by dsimp [cFar,rS]; ring

/-- Combine any capped sign-cube privacy lower bound with sampling and
the calibrated releases on all three full record domains. -/
theorem vectorMinimaxRisk_logRate_from_privacy (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hΛ : 0 < vectorMeanPrivacyScale n ε δ) (hc : 0 ≤ c) (hc₁ : c ≤ 1/64)
    (hPrivate : ENNReal.ofReal (c*((d:ℝ)*min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/
      (vectorMeanPrivacyScale n ε δ)^2))) ≤ vectorSignMinimaxRisk d n ε δ) :
    let a := min 1 (1/(n:ℝ)+(d:ℝ)*vectorMeanPrivacyLog d ε δ/(vectorMeanPrivacyScale n ε δ)^2)
    (ENNReal.ofReal ((c/2)*((d:ℝ)*a)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal ((c/2)*((d:ℝ)*a)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal ((c/2)*a) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*a)) := by
  let R := vectorSignMinimaxRisk d n ε δ
  let s := 1/(n:ℝ)
  let t := (d:ℝ)*vectorMeanPrivacyLog d ε δ/(vectorMeanPrivacyScale n ε δ)^2
  let a := min 1 (s+t)
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hD.le (meaningfulPrivacyLog_nonneg _ _ _)) (sq_nonneg _)
  have hsam : ENNReal.ofReal (c*((d:ℝ)*s)) ≤ R := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans (vectorSignMinimaxRisk_sampling_lower d n hn ε δ)
    calc
      _ ≤ (1/64)*((d:ℝ)*s) := mul_le_mul_of_nonneg_right hc₁ (mul_nonneg hD.le hs)
      _ = _ := by dsimp [s]; ring
  have hcap : a ≤ s+min 1 t := by
    by_cases h : t ≤ 1
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hs)
  have hsign : ENNReal.ofReal ((c/2)*((d:ℝ)*a)) ≤ R := by
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
    have he : 2*((c/2)*((d:ℝ)*a)) ≤ c*((d:ℝ)*s)+c*((d:ℝ)*min 1 t) := calc
      _ = c*((d:ℝ)*a) := by ring
      _ ≤ c*((d:ℝ)*(s+min 1 t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hD.le) hc
      _ = _ := by ring
    calc
      _ = ENNReal.ofReal (2*((c/2)*((d:ℝ)*a))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (c*((d:ℝ)*s)+c*((d:ℝ)*min 1 t)) := ENNReal.ofReal_le_ofReal he
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hc (mul_nonneg hD.le hs))
          (mul_nonneg hc (mul_nonneg hD.le (le_min zero_le_one ht))), two_mul]
        exact add_le_add hsam hPrivate
  have hcube := hsign.trans (vectorSignMinimaxRisk_le_cube d n hε hδ)
  have hball : ENNReal.ofReal ((c/2)*a) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ)
    calc
      _ = (d:ℝ≥0∞)⁻¹ * ENNReal.ofReal ((c/2)*((d:ℝ)*a)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hD,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hsign _
  have hu := vectorMinimaxRisk_logRate_upper d n hd hn hε hε₁ hδ hδ₁ hΛ
  exact ⟨⟨hsign,hu.1⟩,⟨hcube,hu.2.1⟩,⟨hball,hu.2.2⟩⟩

/-- The two relative-logarithmic regimes include
meaningful additive defects under the specified dimension and budget
quantifiers. The packing and pure cases also retain their universal bounds. -/
theorem vectorMinimaxRisk_logRate_part_i :
    ∀ ω : ℝ, 0 < ω → ∃ cω c : ℝ, 0 < cω ∧ 0 < c ∧
    ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ 1 →
    let Λ := vectorMeanPrivacyScale n ε δ
    0 < Λ →
    ((d:ℝ) ≤ Λ ∨ (0 < ε ∧ δ/(Real.exp ε-1) ≤
      cω*(1+min (Real.sqrt (d:ℝ)) ((n:ℝ)*(Real.exp ε-1)))^(-(1+ω)))) →
    let a := min 1 (1/(n:ℝ)+(d:ℝ)*vectorMeanPrivacyLog d ε δ/Λ^2)
    (ENNReal.ofReal (c*((d:ℝ)*a)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal (c*((d:ℝ)*a)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal (c*a) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*a)) := by
  intro ω hω
  obtain ⟨cP,hcP,hPrivate⟩ :=
    vectorSignMinimaxRisk_meaningful_privacy_of_replicated vectorSignMinimaxRisk_highDimLog_replicated_lower ω hω
  let γ := min cP (1/64)
  let c := min (1/384000000000000) (γ/2)
  have hγ : 0 < γ := lt_min hcP (by norm_num)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨Real.exp (-3*(1+ω)), c, Real.exp_pos _, hc, ?_⟩
  intro d n hd hn ε δ hε hε₁ hδ hδ₁ Λ hΛ hcond
  let a := min 1 (1/(n:ℝ)+(d:ℝ)*vectorMeanPrivacyLog d ε δ/Λ^2)
  have ha : 0 ≤ a := le_min (by norm_num) (add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by positivity) (meaningfulPrivacyLog_nonneg _ _ _)) (sq_nonneg _)))
  have hda : 0 ≤ (d:ℝ)*a := mul_nonneg (by positivity) ha
  change (ENNReal.ofReal (c*((d:ℝ)*a)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal (c*((d:ℝ)*a)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*d*a)) ∧
    (ENNReal.ofReal (c*a) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048*a))
  rcases hcond with hdΛ | ⟨hε₀,hsmall⟩
  · obtain ⟨⟨hs,hsu⟩,⟨hq,hqu⟩,⟨hb,hbu⟩⟩ :=
      vectorMinimaxRisk_logRate_of_dimension_le d n hd hn hε hε₁ hδ hδ₁ hdΛ
    have hC : c ≤ 1/384000000000000 := min_le_left _ _
    have hsign : ENNReal.ofReal (c*((d:ℝ)*a)) ≤ ENNReal.ofReal ((d:ℝ)*a/384000000000000) :=
      ENNReal.ofReal_le_ofReal (calc
        _ ≤ (1/384000000000000)*((d:ℝ)*a) := mul_le_mul_of_nonneg_right hC hda
        _ = _ := by ring)
    have hball : ENNReal.ofReal (c*a) ≤ ENNReal.ofReal (a/384000000000000) :=
      ENNReal.ofReal_le_ofReal (calc
        _ ≤ (1/384000000000000)*a := mul_le_mul_of_nonneg_right hC ha
        _ = _ := by ring)
    exact ⟨⟨hsign.trans hs,hsu⟩,⟨hsign.trans hq,hqu⟩,⟨hball.trans hb,hbu⟩⟩
  · have hv := hPrivate d n hd hn hε₀ hε₁ hδ hδ₁ hsmall
    have hγP : γ ≤ cP := min_le_left _ _
    have hγ₁ : γ ≤ 1/64 := min_le_right _ _
    have hpriv := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hγP
      (show 0 ≤ (d:ℝ)*min 1 ((d:ℝ)*vectorMeanPrivacyLog d ε δ/Λ^2) from
        mul_nonneg (by positivity) (le_min (by norm_num)
          (div_nonneg (mul_nonneg (by positivity) (meaningfulPrivacyLog_nonneg _ _ _)) (sq_nonneg _)))))).trans hv
    obtain ⟨⟨hs,hsu⟩,⟨hq,hqu⟩,⟨hb,hbu⟩⟩ :=
      vectorMinimaxRisk_logRate_from_privacy d n hd hn hε hε₁ hδ hδ₁ hΛ hγ.le hγ₁ hpriv
    have hC : c ≤ γ/2 := min_le_right _ _
    have hsign := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hda)
    have hball := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC ha)
    exact ⟨⟨hsign.trans hs,hsu⟩,⟨hsign.trans hq,hqu⟩,⟨hball.trans hb,hbu⟩⟩

end FormalDP
end
