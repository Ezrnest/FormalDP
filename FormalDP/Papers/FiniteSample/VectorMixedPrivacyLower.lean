import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorReplicatedScore

/-! Combining the two score regimes and transferring the mixed privacy lower bound
through resampling. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private def mixedProfile (d A s J : ℝ) : ℝ :=
  min d (min (d^2 * J / A^2) (d / s))

private theorem mixedProfile_nonneg {d A s J : ℝ}
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hJ : 0 ≤ J) :
    0 ≤ mixedProfile d A s J := by
  unfold mixedProfile
  exact le_min hd (le_min (by positivity) (by positivity))

private theorem mixedProfile_eq_scale {d A s J : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hs : 0 < s) :
    mixedProfile d A s J = (d^2 / A^2) * min (A^2 / (d*s)) (min J (A^2/d)) := by
  unfold mixedProfile
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  have h1 : d^2 / A^2 * (A^2 / (d*s)) = d/s := by field_simp
  have h2 : d^2 / A^2 * J = d^2 * J / A^2 := by ring
  have h3 : d^2 / A^2 * (A^2/d) = d := by field_simp
  rw [h1, h2, h3]
  ac_rfl

private theorem vectorSignMinimaxRisk_mixedPrivacy_boundedL (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d)
    {ε δ L₀ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hL₀ : 0 < L₀)
    (hL : let A := (n : ℝ) * (Real.exp ε-1)
          let s := (n : ℝ) * δ
          let J := vectorMeanPrivacyLog d ε δ
          min (A^2 / ((d : ℝ)*s)) (min J (A^2/d)) ≤ L₀) :
    let A := (n : ℝ) * (Real.exp ε-1)
    let s := (n : ℝ) * δ
    let J := vectorMeanPrivacyLog d ε δ
    ENNReal.ofReal ((1/(28800*(L₀+2))) * mixedProfile (d : ℝ) A s J) ≤
      vectorSignMinimaxRisk d n ε δ := by
  let A := (n : ℝ) * (Real.exp ε-1)
  let s := (n : ℝ) * δ
  let J := vectorMeanPrivacyLog d ε δ
  let H := mixedProfile (d : ℝ) A s J
  let D := s*((n : ℝ)+d)
  let k := 1/(28800*(L₀+2))
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := mul_pos hn₀ hδ
  have hA : 0 < A := mul_pos hn₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hD : 0 < D := mul_pos hs (by positivity)
  have hHd : H ≤ (d : ℝ) := min_le_left _ _
  have hHs : H ≤ (d : ℝ)/s := (min_le_right _ _).trans (min_le_right _ _)
  have hHA : H*A^2 ≤ (d : ℝ)^2*L₀ := by
    change min (A^2 / ((d : ℝ)*s)) (min J (A^2/d)) ≤ L₀ at hL
    have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ (d : ℝ)^2 / A^2 by positivity)
    have he := mixedProfile_eq_scale (J := J) hd₀ hA hs
    rw [← he] at hm
    exact (le_div_iff₀ (sq_pos_of_pos hA)).mp (hm.trans_eq (by ring))
  have hHD : H*D ≤ 2*(d : ℝ)^2 := by
    have hnD : (n : ℝ) ≤ d := by exact_mod_cast hnd
    calc
      _ ≤ ((d : ℝ)/s)*D := mul_le_mul_of_nonneg_right hHs hD.le
      _ = (d : ℝ)*((n : ℝ)+d) := by dsimp [D]; field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hnD hd₀.le]
  have hbase := vectorSignMinimaxRisk_independentScore_lower d n hd hn hε.le hδ
  dsimp only at hbase
  change ENNReal.ofReal (k*H) ≤ _
  refine (ENNReal.ofReal_le_ofReal ?_).trans hbase
  change k*H ≤ (d : ℝ)*min 1 ((d : ℝ)/(A^2+D))/(288*(10:ℝ)^2)
  apply (le_div_iff₀ (by norm_num : 0 < 288*(10:ℝ)^2)).mpr
  have hconst : k*H*(288*(10:ℝ)^2) = H/(L₀+2) := by
    unfold k
    have hL₂ : L₀+2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hconst,
    mul_min_of_nonneg _ _ hd₀.le, mul_one]
  apply le_min
  · exact (div_le_iff₀ (show 0 < L₀+2 by positivity)).mpr
      (hHd.trans (by nlinarith only [mul_pos hd₀ hL₀]))
  · have hsum : H*(A^2+D) ≤ (L₀+2)*(d : ℝ)^2 := by
      nlinarith only [hHA,hHD]
    rw [← mul_div_assoc, ← pow_two]
    apply (le_div_iff₀ (show 0 < A^2+D by positivity)).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (show 0 < L₀+2 by positivity)).mpr
      (hsum.trans_eq (by ring))

private theorem mixedProfile_comparable {d A s J A' s' : ℝ}
    (hd : 0 ≤ d) (hs : 0 < s) (hJ : 0 ≤ J)
    (hA' : 0 < A') (hs' : 0 < s') (hA6 : A' ≤ 6*A) (hs6 : s' ≤ 6*s) :
    (1/36 : ℝ) * mixedProfile d A s J ≤ mixedProfile d A' s' J := by
  unfold mixedProfile
  rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (1/36:ℝ)),
    mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (1/36:ℝ))]
  apply min_le_min
  · linarith
  · apply min_le_min
    · rw [show (1/36:ℝ) * (d^2*J/A^2) = d^2*J/(6*A)^2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA')
        (pow_le_pow_left₀ hA'.le hA6 2)
    · have hr : d/(6*s) ≤ d/s' := div_le_div_of_nonneg_left hd hs' hs6
      refine le_trans ?_ hr
      have h := mul_le_mul_of_nonneg_right (show (1/36:ℝ) ≤ 1/6 by norm_num)
        (div_nonneg hd hs.le)
      convert h using 1
      ring

private theorem mixedProfile_resampling_error {d A s J K m : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hs : 0 < s) (hJ : 1 ≤ J)
    (hdA : A ≤ d) (hsA : s ≤ A) (hK : 0 < K) (hm : K*max 1 A ≤ m) :
    d/m ≤ mixedProfile d A s J/K := by
  let B := max 1 A
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBA : A ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBd : d ≤ B * mixedProfile d A s J := by
    unfold mixedProfile
    rw [mul_min_of_nonneg _ _ hB.le, mul_min_of_nonneg _ _ hB.le]
    refine le_min (by nlinarith only [mul_le_mul_of_nonneg_right hB1 hd.le]) (le_min ?_ ?_)
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ (sq_pos_of_pos hA)).mpr
      have h1 : A^2 ≤ B*d := by
        nlinarith only [mul_le_mul_of_nonneg_left hBA hA.le,
          mul_le_mul_of_nonneg_left hdA hB.le]
      have h2 : B*d ≤ B*d*J := by
        simpa using mul_le_mul_of_nonneg_left hJ (mul_nonneg hB.le hd.le)
      nlinarith only [mul_le_mul_of_nonneg_right (h1.trans h2) hd.le]
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ hs).mpr
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hsA.trans hBA) hd.le
  calc
    _ ≤ d/(K*B) := div_le_div_of_nonneg_left hd.le (mul_pos hK hB) hm
    _ ≤ _ := by
      rw [div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hB).mpr (by simpa [mul_comm] using hBd)) hK.le

private theorem mixedPrivacyLog_one_le (d : ℕ) (hd : 0 < d) {ε δ : ℝ} (hδ : 0 < δ) :
    1 ≤ vectorMeanPrivacyLog d ε δ := by
  rw [vectorMeanPrivacyLog, ite_eq_right hδ.ne', le_min_iff]
  constructor
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  · unfold relativeGaussianLog
    linarith only [le_max_left 0 (Real.log ((Real.exp ε-1)/δ))]

set_option maxHeartbeats 900000 in
/-- Resampling reduces the arbitrarily large original sample size to a
size proportional to the multiplicative privacy scale. The log factor
is preserved exactly, and the extra sampling risk is absorbed. -/
private theorem mixedPrivacy_resample {D k : ℝ} (hD : 1 ≤ D) (hk : 0 < k)
    (hhigh : ∀ (d n : ℕ), 0 < d → 0 < n → n ≤ d → ∀ {ε δ : ℝ},
      0 < ε → ε ≤ 1 → 0 < δ → δ < Real.exp ε-1 →
      let A := (n : ℝ)*(Real.exp ε-1)
      let s := (n : ℝ)*δ
      let J := vectorMeanPrivacyLog d ε δ
      D*A ≤ d → ENNReal.ofReal (k * mixedProfile d A s J) ≤ vectorSignMinimaxRisk d n ε δ) :
    ∃ D₁ ≥ (1:ℝ), ∃ c > (0:ℝ),
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ},
        0 < ε → ε ≤ 1 → 0 < δ → δ < Real.exp ε-1 →
        let A := (n : ℝ)*(Real.exp ε-1)
        let s := (n : ℝ)*δ
        let J := vectorMeanPrivacyLog d ε δ
        D₁*max 1 A ≤ d →
        ENNReal.ofReal (c * mixedProfile d A s J) ≤ vectorSignMinimaxRisk d n ε δ := by
  let K : ℝ := max 6 (144/k)
  let D₁ := max (K+1) (6*D)
  have hK6 : 6 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKk : 144/k ≤ K := le_max_right _ _
  have hD₁m : K+1 ≤ D₁ := le_max_left _ _
  have hD₁A : 6*D ≤ D₁ := le_max_right _ _
  have hD₁ : 1 ≤ D₁ := by linarith
  refine ⟨D₁, hD₁, k/144, by positivity, ?_⟩
  intro d n hd hn ε δ hε hε₁ hδ hδa
  let a := Real.exp ε-1
  let A := (n : ℝ)*a
  let s := (n : ℝ)*δ
  let J := vectorMeanPrivacyLog d ε δ
  let H := mixedProfile (d : ℝ) A s J
  let B := max 1 A
  let m := ⌈K*B⌉₊
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := mul_pos hn₀ hδ
  have hA : 0 < A := mul_pos hn₀ ha
  have hsA : s ≤ A := mul_le_mul_of_nonneg_left hδa.le hn₀.le
  have hJ : 1 ≤ J := mixedPrivacyLog_one_le d hd hδ
  have hH : 0 ≤ H := mixedProfile_nonneg hd₀.le hs.le (zero_le_one.trans hJ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBA : A ≤ B := le_max_right _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hm : K*B ≤ (m : ℝ) := Nat.le_ceil _
  have hm6 : 6 ≤ (m : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hB1 hK0.le
    linarith
  have hm₂ : 2 ≤ m := by
    exact_mod_cast (show (2:ℝ) ≤ (m : ℝ) by linarith)
  have hm₀ : 0 < m := by omega
  letI : NeZero m := ⟨hm₀.ne'⟩
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hceil : (m : ℝ) < K*B+1 := Nat.ceil_lt_add_one (mul_nonneg hK0.le hB.le)
  have hmA : 6*A ≤ (m : ℝ) := by
    calc
      _ ≤ 6*B := mul_le_mul_of_nonneg_left hBA (by norm_num)
      _ ≤ K*B := mul_le_mul_of_nonneg_right hK6 hB.le
      _ ≤ _ := hm
  change D₁*B ≤ d → ENNReal.ofReal ((k/144)*H) ≤ vectorSignMinimaxRisk d n ε δ
  intro hdim
  have hmd : m ≤ d := by
    have hu : (K+1)*B ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_right hD₁m hB.le).trans hdim
    exact_mod_cast (show (m : ℝ) ≤ d by nlinarith only [hceil,hB1,hu])
  have hdA : A ≤ (d : ℝ) := by
    exact hBA.trans ((by simpa using mul_le_mul_of_nonneg_right hD₁ hB.le : B ≤ D₁*B).trans hdim)
  let cPlus := (1 + (m : ℝ)⁻¹ * a) ^ n
  let cMinus := (1 + (m : ℝ)⁻¹ * (Real.exp (-ε)-1)) ^ n
  let ρ := cPlus/cMinus
  let a' := ρ-1
  let ε' := Real.log ρ
  let q := δ/a
  let δ' := q*a'
  let A' := (m : ℝ)*a'
  let s' := (m : ℝ)*δ'
  have hscale := resamplingPrivacyScale_bounds hm₂ hε hε₁ hn hmA
  change 0 < a' ∧ a' ≤ 1 ∧ A/2 ≤ A' ∧ A' ≤ 6*A at hscale
  have ha' : 0 < a' := hscale.1
  have hρ1 : 1 < ρ := by linarith only [(show 0 < ρ-1 from ha')]
  have hρ : 0 < ρ := zero_lt_one.trans hρ1
  have hε' : 0 < ε' := Real.log_pos hρ1
  have hε'₁ : ε' ≤ 1 := (Real.log_le_sub_one_of_pos hρ).trans hscale.2.1
  have he : Real.exp ε'-1 = a' := by unfold ε' a'; rw [Real.exp_log hρ]
  have hq : 0 < q := div_pos hδ ha
  have hq1 : q < 1 := (div_lt_one₀ ha).mpr hδa
  have hδ' : 0 < δ' := mul_pos hq ha'
  have hδ'a : δ' < Real.exp ε'-1 := by
    change q*a' < Real.exp ε'-1
    rw [he]
    simpa using mul_lt_mul_of_pos_right hq1 ha'
  have hA' : 0 < A' := mul_pos hmR ha'
  have hs' : 0 < s' := mul_pos hmR hδ'
  have hJ' : vectorMeanPrivacyLog d ε' δ' = J := by
    have hrat : a'/δ' = a/δ := by
      unfold δ' q
      field_simp
    rw [show J = vectorMeanPrivacyLog d ε δ from rfl,
      vectorMeanPrivacyLog, ite_eq_right hδ'.ne', vectorMeanPrivacyLog, ite_eq_right hδ.ne']
    unfold relativeGaussianLog
    rw [he, hrat]
  have hA6 : A' ≤ 6*A := hscale.2.2.2
  have hs6 : s' ≤ 6*s := by
    have hh : q*A = s := by unfold A q s; field_simp
    rw [show s' = q*A' by unfold s' A' δ'; ring, ← hh]
    nlinarith only [mul_le_mul_of_nonneg_left hA6 hq.le]
  have hdA' : D*A' ≤ (d : ℝ) := calc
    _ ≤ D*(6*A) := mul_le_mul_of_nonneg_left hA6 (zero_le_one.trans hD)
    _ = (6*D)*A := by ring
    _ ≤ (6*D)*B := mul_le_mul_of_nonneg_left hBA (by linarith)
    _ ≤ D₁*B := mul_le_mul_of_nonneg_right hD₁A hB.le
    _ ≤ _ := hdim
  have hlow := hhigh d m hd hm₀ hmd hε' hε'₁ hδ' hδ'a
  dsimp only at hlow
  rw [he, hJ'] at hlow
  have hlow' : ENNReal.ofReal (k * mixedProfile d A' s' J) ≤ vectorSignMinimaxRisk d m ε' δ' :=
    hlow hdA'
  have hcmp := mixedProfile_comparable hd₀.le hs (zero_le_one.trans hJ) hA' hs' hA6 hs6
  have hsh := vectorSignMinimaxRisk_resampled_le (d := d) (n := n) hm₂ hε hδ.le
  dsimp only at hsh
  let R := vectorSignMinimaxRisk d n ε δ
  have htotal : ENNReal.ofReal ((k/36)*H) ≤ 2*R + 2*ENNReal.ofReal ((d : ℝ)/m) := by
    have heq : (k/36)*H = k*((1/36)*H) := by ring
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcmp hk.le)).trans (hlow'.trans hsh)
  have herr : (d : ℝ)/m ≤ H/K :=
    mixedProfile_resampling_error hd₀ hA hs hJ hdA hsA hK0 hm
  have hvar : (d : ℝ)/m ≤ k/144*H := by
    refine herr.trans ?_
    have h := div_le_div_of_nonneg_left hH (by positivity : 0 < 144/k) hKk
    exact h.trans_eq (by field_simp)
  have hR : R ≠ ⊤ := by
    have h := vectorMeanMinimaxRisk_le_radius (n := n) (vectorSignRecordValue (d := d))
      (Real.sqrt_nonneg _) (fun x => (vectorSignRecordValue_norm x).le) hε.le hδ.le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hfin : 2*R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hR
  have hfin' : (2 : ℝ≥0∞)*ENNReal.ofReal ((d : ℝ)/m) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hfin'⟩) htotal
  rw [ENNReal.toReal_add hfin hfin', ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (k/36)*H),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (d : ℝ)/m)] at hr
  norm_num at hr
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hR)
  linarith only [hr,hvar]

set_option maxHeartbeats 650000 in
/-- The mixed-budget privacy lower bound in dimensions above a universal
multiple of the effective privacy scale, for every sample size. The
large-`L` hypothesis is the same-experiment two-level score bound
already converted to minimax risk. -/
theorem vectorSignMinimaxRisk_mixedPrivacy_lower_of_largeL
    (hlarge : ∃ D ≥ (1:ℝ), ∃ L₀ > (0:ℝ), ∃ k > (0:ℝ),
      ∀ (d n : ℕ), 0 < d → 0 < n → n ≤ d → ∀ {ε δ : ℝ},
        0 < ε → ε ≤ 1 → 0 < δ → δ < Real.exp ε-1 →
        let A := (n : ℝ)*(Real.exp ε-1)
        let s := (n : ℝ)*δ
        let J := vectorMeanPrivacyLog d ε δ
        D*A ≤ d → L₀ ≤ min (A^2/((d:ℝ)*s)) (min J (A^2/d)) →
        ENNReal.ofReal (k * min (d:ℝ) (min ((d:ℝ)^2*J/A^2) ((d:ℝ)/s))) ≤
          vectorSignMinimaxRisk d n ε δ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ),
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ {ε δ : ℝ},
        0 < ε → ε ≤ 1 → 0 < δ → δ < Real.exp ε-1 →
        let A := (n : ℝ)*(Real.exp ε-1)
        let s := (n : ℝ)*δ
        let J := vectorMeanPrivacyLog d ε δ
        D*max 1 A ≤ d →
        ENNReal.ofReal (c * min (d:ℝ) (min ((d:ℝ)^2*J/A^2) ((d:ℝ)/s))) ≤
          vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨D,hD,L₀,hL₀,k,hk,hbound⟩ := hlarge
  let c := min k (1/(28800*(L₀+2)))
  have hc : 0 < c := lt_min hk (by positivity)
  apply mixedPrivacy_resample hD hc
  intro d n hd hn hnd ε δ hε hε₁ hδ hδa
  let A := (n : ℝ)*(Real.exp ε-1)
  let s := (n : ℝ)*δ
  let J := vectorMeanPrivacyLog d ε δ
  let L := min (A^2/((d:ℝ)*s)) (min J (A^2/d))
  let H := mixedProfile (d:ℝ) A s J
  have hH : 0 ≤ H :=
    mixedProfile_nonneg (by positivity) (by positivity)
      (zero_le_one.trans (mixedPrivacyLog_one_le d hd hδ))
  change D*A ≤ d → ENNReal.ofReal (c*H) ≤ _
  intro hdim
  by_cases h : L₀ ≤ L
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hH)).trans
      (hbound d n hd hn hnd hε hε₁ hδ hδa hdim h)
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hH)).trans
      (vectorSignMinimaxRisk_mixedPrivacy_boundedL d n hd hn hnd hε hδ hL₀ (le_of_not_ge h))

end FormalDP
