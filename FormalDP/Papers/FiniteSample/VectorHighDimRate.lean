import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.Papers.FiniteSample.VectorReplicatedRate
import FormalDP.Papers.FiniteSample.VectorNoise
import FormalDP.Papers.FiniteSample.VectorUpper

/-! Matching vector mean rates obtained by the independent-row and replicated score comparisons. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

private theorem vectorHighDimSubsampling_profile_le (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c₀ C₀ C : ℝ} (hδ : 0 < δ)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC : 0 < C)
    (hdim : c₀ * (n : ℝ) ≤ d)
    (hbudget : (n : ℝ) * (Real.exp ε - 1)^2 ≤ C₀ * (d : ℝ) * δ) :
    let A := (n : ℝ) * (Real.exp ε - 1)
    let D := (n : ℝ) * δ * ((n : ℝ) + d)
    let a := min 1 (((n : ℝ) * δ)⁻¹)
    let K := C * (C₀ + 1 + c₀⁻¹)
    ENNReal.ofReal ((d : ℝ) * a / K) ≤
      ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) / (A^2 + D)) / C) := by
  let A := (n : ℝ) * (Real.exp ε - 1)
  let D := (n : ℝ) * δ * ((n : ℝ) + d)
  let q := (n : ℝ) * δ
  let T := C₀ + 1 + c₀⁻¹
  let a := min 1 q⁻¹
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < q := mul_pos hnR hδ
  have hT1 : 1 ≤ T := by dsimp [T]; linarith [inv_pos.mpr hc₀]
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hD : 0 < D := by dsimp [D]; positivity
  have hV : 0 < A ^ 2 + D := add_pos_of_nonneg_of_pos (sq_nonneg _) hD
  have hvol : A ^ 2 + D ≤ T * q * (d : ℝ) := by
    simpa only [A, D, q, T, mul_assoc] using
      (vectorHighDimSubsampling_volume (v := Real.exp ε - 1) hnR hδ.le hc₀ hdim hbudget)
  have hc : a / T ≤ min 1 ((d : ℝ) / (A ^ 2 + D)) := by
    apply le_min
    · apply (div_le_one₀ hT).2
      exact (min_le_left _ _).trans hT1
    · calc
        _ ≤ q⁻¹ / T := div_le_div_of_nonneg_right (min_le_right _ _) hT.le
        _ = 1 / (T * q) := by ring_nf
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos hT hq) hV).2
          linarith
  apply ENNReal.ofReal_le_ofReal
  have he : (d : ℝ) * a / (C * T) = (d : ℝ) * (a / T) / C := by ring_nf
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hdR.le) hC.le

/-- The independent-row privacy lower bound implies the matching
high-dimensional subsampling rate on all three record domains. -/
private theorem vectorMinimaxRisk_subsampling_rate_of_independent_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c₀ C₀ C : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC : 0 < C)
    (hdim : c₀ * (n : ℝ) ≤ d)
    (hbudget : (n : ℝ) * (Real.exp ε - 1)^2 ≤ C₀ * (d : ℝ) * δ)
    (hLower :
      let A := (n : ℝ) * (Real.exp ε - 1)
      let D := (n : ℝ) * δ * ((n : ℝ) + d)
      ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) / (A^2 + D)) / C) ≤
        vectorSignMinimaxRisk d n ε δ) :
    let a := min 1 (((n : ℝ) * δ)⁻¹)
    let K := C * (C₀ + 1 + c₀⁻¹)
    (ENNReal.ofReal ((d : ℝ) * a / K) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * a)) ∧
    (ENNReal.ofReal ((d : ℝ) * a / K) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * a)) ∧
    (ENNReal.ofReal (a / K) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * a)) := by
  let T := C₀ + 1 + c₀⁻¹
  let a := min 1 (((n : ℝ) * δ)⁻¹)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : ENNReal.ofReal ((d : ℝ) * a / (C * T)) ≤ vectorSignMinimaxRisk d n ε δ :=
    (vectorHighDimSubsampling_profile_le d n hd hn hδ hc₀ hC₀ hC hdim hbudget).trans hLower
  have hcube := hs.trans (vectorSignMinimaxRisk_le_cube d n hε hδ.le)
  have hball : ENNReal.ofReal (a / (C * T)) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ.le)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((d : ℝ) * a / (C * T)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hdR,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hdR.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hs _
  have hu := vectorMinimaxRisk_subsampling_upper d n hn hε hδ hδ1
  exact ⟨⟨hs, hu.1⟩, ⟨hcube, hu.2.1⟩, ⟨hball, hu.2.2⟩⟩


/-- Combine the intermediate high-dimensional privacy term and the sampling
term, retaining the logarithmic matching condition and diameter cap. -/
theorem vectorMinimaxRisk_highDimLog_from_intermediate (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 64 ≤ C)
    (hmatch : c * min (vectorMeanPrivacyLog d ε δ) (((n:ℝ)*(Real.exp ε-1))^2/d) ≤
      1 + Real.log ((n:ℝ)*(Real.exp ε-1)^2/((d:ℝ)*δ)))
    (hIntermediate :
      let A := (n : ℝ) * (Real.exp ε - 1)
      let Xi := (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)
      ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2) / C) ≤
        vectorSignMinimaxRisk d n ε δ) :
    let L := vectorMeanPrivacyScale n ε δ
    let J := vectorMeanPrivacyLog d ε δ
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / L ^ 2)
    (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (c * a / (2 * C)) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) := by
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let t := (d : ℝ) * J / L ^ 2
  let s := 1 / (n : ℝ)
  let a := min 1 (s + t)
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 < L := mul_pos hN (add_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) hδ)
  have hC0 : 0 < C := (by norm_num : (0 : ℝ) < 64).trans_le hC
  have ht : 0 ≤ t := by
    unfold t
    apply div_nonneg (mul_nonneg hD.le _) (sq_nonneg _)
    unfold J vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min hD.le (by unfold relativeGaussianLog; positivity)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hpriv : ENNReal.ofReal (c * ((d : ℝ) * min 1 t) / C) ≤ vectorSignMinimaxRisk d n ε δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hIntermediate
    exact div_le_div_of_nonneg_right
      (vectorHighDimLog_privacy_lower hn hd hε hδ hc.le hc1 hmatch) hC0.le
  have hsam : ENNReal.ofReal (c * ((d : ℝ) * s) / C) ≤ vectorSignMinimaxRisk d n ε δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (vectorSignMinimaxRisk_sampling_lower d n hn ε δ)
    have hs' : (d : ℝ) / (64 * n) = ((d : ℝ) * s) / 64 := by dsimp [s]; ring
    rw [hs']
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (mul_nonneg hD.le hs) hc1) hC0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hD.le hs) (by norm_num) hC)
  have hcap : a ≤ s + min 1 t := by
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
  have hsign : ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorSignMinimaxRisk d n ε δ := by
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
    have hcoef := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hD.le) hc.le) hC0.le
    have he : 2 * (c * ((d : ℝ) * a) / (2 * C)) ≤
        c * ((d : ℝ) * s) / C + c * ((d : ℝ) * min 1 t) / C := by
      calc
        _ = c * ((d : ℝ) * a) / C := by ring_nf
        _ ≤ c * ((d : ℝ) * (s + min 1 t)) / C := hcoef
        _ = _ := by ring_nf
    calc
      _ = ENNReal.ofReal (2 * (c * ((d : ℝ) * a) / (2 * C))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (c * ((d : ℝ) * s) / C + c * ((d : ℝ) * min 1 t) / C) :=
        ENNReal.ofReal_le_ofReal he
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ c * ((d : ℝ) * s) / C)
          (div_nonneg (mul_nonneg hc.le (mul_nonneg hD.le (le_min zero_le_one ht))) hC0.le),
          two_mul]
        exact add_le_add hsam hpriv
  have hcube := hsign.trans (vectorSignMinimaxRisk_le_cube d n hε.le hδ.le)
  have hball : ENNReal.ofReal (c * a / (2 * C)) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε.le hδ.le)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hD,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hsign _
  have hu := vectorMinimaxRisk_logRate_upper d n hd hn hε.le hε1 hδ.le hδ1 hL
  exact ⟨⟨hsign, hu.1⟩, ⟨hcube, hu.2.1⟩, ⟨hball, hu.2.2⟩⟩

/-- High-dimensional subsampling achieves
matching rates on all three record domains. -/
theorem vectorMinimaxRisk_subsampling_rate (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c₀ C₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hdim : c₀ * (n : ℝ) ≤ d)
    (hbudget : (n : ℝ) * (Real.exp ε - 1)^2 ≤ C₀ * (d : ℝ) * δ) :
    let a := min 1 (((n : ℝ) * δ)⁻¹)
    let K := 288 * (10 : ℝ)^2 * (C₀ + 1 + c₀⁻¹)
    (ENNReal.ofReal ((d : ℝ) * a / K) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * a)) ∧
    (ENNReal.ofReal ((d : ℝ) * a / K) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * a)) ∧
    (ENNReal.ofReal (a / K) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * a)) :=
  vectorMinimaxRisk_subsampling_rate_of_independent_lower d n hd hn hε hδ hδ1 hc₀ hC₀
    (by norm_num) hdim hbudget (vectorSignMinimaxRisk_independentScore_lower d n hd hn hε hδ)

/-- In the subsampling regime covered by the independent-row comparison the
same rate already holds over coordinate-product sign populations. Privacy
still ranges over all record replacements on the sign cube. -/
theorem vectorSignProductMinimaxRisk_subsampling_rate (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ c₀ C₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hdim : c₀ * (n : ℝ) ≤ d)
    (hbudget : (n : ℝ) * (Real.exp ε - 1)^2 ≤ C₀ * (d : ℝ) * δ) :
    let a := min 1 (((n : ℝ) * δ)⁻¹)
    let K := 288 * (10 : ℝ)^2 * (C₀ + 1 + c₀⁻¹)
    ENNReal.ofReal ((d : ℝ) * a / K) ≤ vectorSignProductMinimaxRisk d n ε δ ∧
      vectorSignProductMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * a) := by
  exact ⟨(vectorHighDimSubsampling_profile_le d n hd hn hδ hc₀ hC₀
    (by norm_num) hdim hbudget).trans
    (vectorSignProductMinimaxRisk_independentScore_lower d n hd hn hε hδ),
    (vectorSignProductMinimaxRisk_le_sign d n ε δ).trans
      (vectorMinimaxRisk_subsampling_upper d n hn hε hδ hδ1).1⟩

/-- The specialization to independent coordinates
with (d=N), (e^\epsilon-1=N^{-1/3}), and (\delta=N^{-1/2}). -/
theorem vectorSignProductMinimaxRisk_sqrtSample (n : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε : 0 ≤ ε) (hbudget : Real.exp ε - 1 = (n : ℝ) ^ (-(1 / 3) : ℝ)) :
    ENNReal.ofReal (Real.sqrt (n : ℝ) / 86400) ≤
      vectorSignProductMinimaxRisk n n ε ((n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
    vectorSignProductMinimaxRisk n n ε ((n : ℝ) ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
  let N : ℝ := n
  let δ := N ^ (-(1 / 2) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hscale : (Real.exp ε - 1) ^ 2 ≤ δ := by
    rw [hbudget, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h := vectorSignProductMinimaxRisk_subsampling_rate n n hn hn hε hδ hδ1
    (c₀ := 1) (C₀ := 1) (by norm_num) (by norm_num) (by simp)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_left hscale hN.le)
  have hNδ : N * δ = Real.sqrt N := by
    calc
      N * δ = N ^ (1 : ℝ) * N ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN]; norm_num
      _ = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
  have hS1 : 1 ≤ Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
  have he : N * min 1 ((N * δ)⁻¹) = Real.sqrt N := by
    rw [hNδ, min_eq_right (inv_le_one_of_one_le₀ hS1)]
    calc
      _ = (Real.sqrt N)^2 * (Real.sqrt N)⁻¹ := by rw [Real.sq_sqrt hN.le]
      _ = _ := by field_simp
  dsimp only at h
  change ENNReal.ofReal (N * min 1 ((N * δ)⁻¹) / (288 * (10 : ℝ)^2 * (1 + 1 + (1 : ℝ)⁻¹))) ≤ _ ∧
    _ ≤ ENNReal.ofReal (2 * N * min 1 ((N * δ)⁻¹)) at h
  have hl : ENNReal.ofReal (Real.sqrt N / 86400) ≤ vectorSignProductMinimaxRisk n n ε δ := by
    rw [← he]
    norm_num at h ⊢
    exact h.1
  have hu : vectorSignProductMinimaxRisk n n ε δ ≤ ENNReal.ofReal (2 * Real.sqrt N) := by
    have hh := h.2
    rwa [mul_assoc, he] at hh
  exact ⟨hl, hu⟩

/-- The capped logarithmic privacy lower bound in either of the small-log
or small-multiplicative-budget regimes. -/
theorem vectorSignMinimaxRisk_highDimLog_independent_lower (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hXi : 1 ≤ (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ))
    (hsmall : Real.log ((n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)) ≤ 2 ∨
      ((n : ℝ) * (Real.exp ε - 1))^2 / (d : ℝ) ≤ 2) :
    let A := (n : ℝ) * (Real.exp ε - 1)
    let Xi := (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)
    ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2) /
      (9 * (288 * (10 : ℝ)^2))) ≤ vectorSignMinimaxRisk d n ε δ := by
  have h := vectorHighDimLog_independent_lower
    (show 0 < (n : ℝ) by exact_mod_cast hn) (show 0 < (d : ℝ) by exact_mod_cast hd)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) hδ
    (show (n : ℝ) ≤ (d : ℝ) by exact_mod_cast hnd) hXi hsmall
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (vectorSignMinimaxRisk_independentScore_lower d n hd hn hε.le hδ)
  calc
    _ ≤ 9 * ((d : ℝ) * min 1 ((d : ℝ) / (((n : ℝ) * (Real.exp ε - 1))^2 +
        (n : ℝ) * δ * ((n : ℝ) + d)))) / (9 * (288 * (10 : ℝ)^2)) :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

/-- Matching rate on all three domains when either of the two small regimes
allows the independent-row comparison to attain the lower bound. -/
theorem vectorMinimaxRisk_highDimLog_small_rate (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d)
    {ε δ c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hXi : 1 ≤ (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ))
    (hsmall : Real.log ((n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)) ≤ 2 ∨
      ((n : ℝ) * (Real.exp ε - 1))^2 / (d : ℝ) ≤ 2)
    (hmatch : c * min (vectorMeanPrivacyLog d ε δ) (((n : ℝ) * (Real.exp ε - 1))^2 / d) ≤
      1 + Real.log ((n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ))) :
    let L := vectorMeanPrivacyScale n ε δ
    let J := vectorMeanPrivacyLog d ε δ
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / L^2)
    let C := 9 * (288 * (10 : ℝ)^2)
    (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (c * a / (2 * C)) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) :=
  vectorMinimaxRisk_highDimLog_from_intermediate d n hd hn hε hε1 hδ hδ1 hc hc1
    (by norm_num) hmatch (vectorSignMinimaxRisk_highDimLog_independent_lower d n hd hn hnd hε hδ hXi hsmall)




/-- The intermediate capped logarithmic sign-cube lower bound in every
parameter range covered by the high-dimensional comparison. -/
theorem vectorSignMinimaxRisk_highDimLog_lower :
    ∃ Cstar C : ℝ, 2 ≤ Cstar ∧ 64 ≤ C ∧
      ∀ (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d) {ε δ : ℝ}
        (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ),
        let A := (n : ℝ) * (Real.exp ε - 1)
        let Xi := (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)
        Cstar * A ≤ d → 1 ≤ Xi →
        ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2) / C) ≤
          vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨c, hc, Cstar, hCstar, hlower⟩ := vectorSignMinimaxRisk_highDimLog_replicated_lower
  let C : ℝ := max (9 * (288 * 10^2)) c⁻¹
  have hC9 : (9 * (288 * 10^2) : ℝ) ≤ C := le_max_left _ _
  have hC64 : 64 ≤ C := (by norm_num : (64 : ℝ) ≤ 9 * (288 * 10^2)).trans hC9
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 64).trans_le hC64
  refine ⟨Cstar, C, hCstar, hC64, ?_⟩
  intro d n hd hn hnd ε δ hε hε1 hδ A Xi hdA hXi
  let a := (d : ℝ) * min 1 ((d : ℝ) * (1 + Real.log Xi) / A^2)
  have hlog := Real.log_nonneg hXi
  have ha : 0 ≤ a := by
    unfold a
    exact mul_nonneg (Nat.cast_nonneg _) (le_min zero_le_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)))
  by_cases hs : Real.log Xi ≤ 2 ∨ A^2 / (d : ℝ) ≤ 2
  · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left ha
      (by norm_num) hC9)).trans
      (vectorSignMinimaxRisk_highDimLog_independent_lower d n hd hn hnd hε hδ hXi hs)
  · push_neg at hs
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hlower d n hd hn hε hε1 hδ hdA hs.1 hs.2)
    change a / C ≤ c * a
    have hi : c⁻¹ ≤ C := le_max_right _ _
    calc
      _ ≤ a / c⁻¹ := div_le_div_of_nonneg_left ha (inv_pos.mpr hc) hi
      _ = _ := by rw [div_inv_eq_mul, mul_comm]

/-- Under the logarithmic matching condition, the high-dimensional
bounds match on the sign cube, closed cube and unit ball. -/
theorem vectorMinimaxRisk_highDimLog_rate :
    ∃ Cstar C : ℝ, 2 ≤ Cstar ∧ 64 ≤ C ∧
      ∀ (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hnd : n ≤ d) {ε δ c : ℝ}
        (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
        (hc : 0 < c) (hc1 : c ≤ 1),
        let A := (n : ℝ) * (Real.exp ε - 1)
        let Xi := (n : ℝ) * (Real.exp ε - 1)^2 / ((d : ℝ) * δ)
        let Λ := vectorMeanPrivacyScale n ε δ
        let J := vectorMeanPrivacyLog d ε δ
        let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / Λ^2)
        Cstar * A ≤ d → 1 ≤ Xi → c * min J (A^2/d) ≤ 1 + Real.log Xi →
        (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorSignMinimaxRisk d n ε δ ∧
          vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
        (ENNReal.ofReal (c * ((d : ℝ) * a) / (2 * C)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
          vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
        (ENNReal.ofReal (c * a / (2 * C)) ≤ vectorBallMinimaxRisk d n ε δ ∧
          vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) := by
  obtain ⟨Cstar, C, hCstar, hC, hlower⟩ := vectorSignMinimaxRisk_highDimLog_lower
  refine ⟨Cstar, C, hCstar, hC, ?_⟩
  intro d n hd hn hnd ε δ c hε hε1 hδ hδ1 hc hc1 A Xi Λ J a hdA hXi hmatch
  exact vectorMinimaxRisk_highDimLog_from_intermediate d n hd hn hε hε1 hδ hδ1 hc hc1
    hC hmatch (hlower d n hd hn hnd hε hε1 hδ hdA hXi)

end FormalDP
end
