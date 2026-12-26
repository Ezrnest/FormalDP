import FormalDP.Papers.FiniteSample.VectorPackingCalibration
import FormalDP.Papers.FiniteSample.VectorMultiTypeRisk
import FormalDP.Papers.FiniteSample.VectorNoise

/-! Quantitative packing lower bounds and the logarithmic regime below the effective budget. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

/-- The rate obtained from multi-type population packing. -/
theorem vectorSignMinimaxRisk_rareTypePacking_lower (d n : ℕ) (hd : 8000 ≤ d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let B := max 1 (vectorMeanPrivacyScale n ε δ)
    let D := min (d : ℝ) B
    let J := if δ = 0 then D else min D (relativeGaussianLog ε δ)
    ENNReal.ofReal ((d : ℝ) * D * J / (192000000000000 * B ^ 2)) ≤ vectorSignMinimaxRisk d n ε δ := by
  let B := max 1 (vectorMeanPrivacyScale n ε δ)
  let D := min (d : ℝ) B
  let J := if δ = 0 then D else min D (relativeGaussianLog ε δ)
  obtain ⟨k, M, p, hk, hM, hp, hkp, hgeom, hrate, hbudget⟩ :=
    exists_vectorRarePacking_parameters d n hd hε hδ hL
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let mass : Set.Icc (0 : ℝ) 1 := ⟨(k : ℝ) * p, mul_nonneg hkR.le hp, hkp⟩
  have he : mass.val / (k : ℝ) = p := by dsimp [mass]; field_simp
  have hb : let q := mass.val / (k : ℝ)
    (1 + q * (Real.exp ε - 1)) ^ n / (M : ℝ) +
      (if ε = 0 then (n : ℝ) * q * δ
        else δ * ((1 + q * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2 := by
    dsimp only
    rw [he]
    exact hbudget
  have h := vectorSignMinimaxRisk_multitype_packing_lower d n k M (zero_lt_one.trans_le (by omega)) hk
    (zero_lt_one.trans_le (by omega)) hgeom mass hε hδ hb
  refine (ENNReal.ofReal_le_ofReal ?_).trans h
  change (d : ℝ) * D * J / (192000000000000 * B ^ 2) ≤ _
  have hh := mul_le_mul_of_nonneg_left hrate (show (0 : ℝ) ≤ (d : ℝ) / 192000000000000 by positivity)
  change (d : ℝ) / 192000000000000 * (D * J / B ^ 2) ≤
    (d : ℝ) / 192000000000000 * (1000000000000 * (k : ℝ) * p ^ 2) at hh
  calc
    _ = (d : ℝ) / 192000000000000 * (D * J / B ^ 2) := by ring
    _ ≤ _ := hh
    _ = (d : ℝ) * mass.val ^ 2 / (192 * (k : ℝ)) := by
      dsimp [mass]
      field_simp
      ring

private theorem vectorPrivacyLog_nonneg (d : ℕ) (ε δ : ℝ) : 0 ≤ vectorMeanPrivacyLog d ε δ := by
  unfold vectorMeanPrivacyLog
  split_ifs
  · positivity
  · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)

private theorem vectorPrivacyLog_le_dimension (d : ℕ) (ε δ : ℝ) :
    vectorMeanPrivacyLog d ε δ ≤ d := by
  unfold vectorMeanPrivacyLog
  split_ifs
  · rfl
  · exact min_le_left _ _

/-- Matching rates when `d ≤ Λ`, on all three full
record domains and uniformly over both budget components. -/
theorem vectorMinimaxRisk_logRate_of_dimension_le (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdL : (d : ℝ) ≤ vectorMeanPrivacyScale n ε δ) :
    let L := vectorMeanPrivacyScale n ε δ
    let J := vectorMeanPrivacyLog d ε δ
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / L ^ 2)
    (ENNReal.ofReal ((d : ℝ) * a / 384000000000000) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal ((d : ℝ) * a / 384000000000000) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (a / 384000000000000) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) := by
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let s := 1 / (n : ℝ)
  let t := (d : ℝ) * J / L ^ 2
  let a := min 1 (s + t)
  let C : ℝ := 192000000000000
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hL1 : 1 ≤ L := hD1.trans hdL
  have hL : 0 < L := hD.trans_le hdL
  have hJ : 0 ≤ J := vectorPrivacyLog_nonneg d ε δ
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hD.le hJ) (sq_nonneg _)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hC : 0 < C := by norm_num [C]
  have hsam : ENNReal.ofReal ((d : ℝ) * s / C) ≤ vectorSignMinimaxRisk d n ε δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (vectorSignMinimaxRisk_sampling_lower d n hn ε δ)
    have he : (d : ℝ) / (64 * n) = (d : ℝ) * s / 64 := by dsimp [s]; ring
    rw [he]
    exact div_le_div_of_nonneg_left (mul_nonneg hD.le hs) (by norm_num) (by norm_num [C])
  have hpri : ENNReal.ofReal ((d : ℝ) * t / C) ≤ vectorSignMinimaxRisk d n ε δ := by
    by_cases hbig : 8000 ≤ d
    · have h := vectorSignMinimaxRisk_rareTypePacking_lower d n hbig hε hδ hL
      have he : max 1 L = L := max_eq_right hL1
      have hmin : min (d : ℝ) L = d := min_eq_left hdL
      change ENNReal.ofReal ((d : ℝ) * min (d : ℝ) (max 1 L) *
        (if δ = 0 then min (d : ℝ) (max 1 L) else min (min (d : ℝ) (max 1 L)) (relativeGaussianLog ε δ)) /
        (C * (max 1 L) ^ 2)) ≤ _ at h
      rw [he, hmin, ← vectorMeanPrivacyLog] at h
      convert h using 2
      unfold t J
      ring
    · have h := (vectorMinimaxRisk_transport_lower d n hd hε hδ).1
      change ENNReal.ofReal ((d : ℝ) / (64 * (max 1 L) ^ 2)) ≤ _ at h
      rw [max_eq_right hL1] at h
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      have hd8 : (d : ℝ) ≤ 8000 := by exact_mod_cast (le_of_lt (lt_of_not_ge hbig))
      have hJ8 : J ≤ 8000 := (vectorPrivacyLog_le_dimension d ε δ).trans hd8
      have hprod : (d : ℝ) * J ≤ (64000000 : ℝ) := by
        nlinarith only [mul_le_mul hd8 hJ8 hJ (show (0 : ℝ) ≤ 8000 by norm_num)]
      have htmp : ((d : ℝ) * J) / C ≤ 1 / 64 := by
        apply (div_le_iff₀ hC).2
        linarith [show C / 64 ≥ (64000000 : ℝ) by norm_num [C]]
      have htmp' := mul_le_mul_of_nonneg_right htmp (show (0 : ℝ) ≤ (d : ℝ) / L ^ 2 by positivity)
      have he₁ : (d : ℝ) * t / C = ((d : ℝ) * J / C) * ((d : ℝ) / L ^ 2) := by
        unfold t
        ring
      have he₂ : (d : ℝ) / (64 * L ^ 2) = (1 / 64) * ((d : ℝ) / L ^ 2) := by ring
      rw [he₁, he₂]
      exact htmp'
  have hsign : ENNReal.ofReal ((d : ℝ) * a / (2 * C)) ≤ vectorSignMinimaxRisk d n ε δ := by
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
    have hr : 2 * ((d : ℝ) * a / (2 * C)) ≤ (d : ℝ) * s / C + (d : ℝ) * t / C := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (s + t)) hD.le
      have h' := div_le_div_of_nonneg_right h hC.le
      change (d : ℝ) * a / C ≤ (d : ℝ) * (s + t) / C at h'
      linarith
    calc
      _ = ENNReal.ofReal (2 * ((d : ℝ) * a / (2 * C))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal ((d : ℝ) * s / C + (d : ℝ) * t / C) := ENNReal.ofReal_le_ofReal hr
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ (d : ℝ) * s / C)
          (by positivity : 0 ≤ (d : ℝ) * t / C), two_mul]
        exact add_le_add hsam hpri
  have hcube := hsign.trans (vectorSignMinimaxRisk_le_cube d n hε hδ)
  have hball : ENNReal.ofReal (a / (2 * C)) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((d : ℝ) * a / (2 * C)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hD,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hsign _
  have hu := vectorMinimaxRisk_logRate_upper d n hd hn hε hε1 hδ hδ1 hL
  have he : 2 * C = 384000000000000 := by norm_num [C]
  rw [he] at hsign hcube hball
  exact ⟨⟨hsign, hu.1⟩, ⟨hcube, hu.2.1⟩, ⟨hball, hu.2.2⟩⟩

/-- A sufficiently small relative defect gives the capped logarithmic rate
above the effective budget whenever the logarithmic factor is at least a
fixed positive fraction of that budget. -/
theorem vectorMinimaxRisk_logRate_of_log_at_least_budget_fraction
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ ξ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ)
    (hdL : vectorMeanPrivacyScale n ε δ ≤ (d : ℝ))
    (hJ : ξ * max 1 (vectorMeanPrivacyScale n ε δ) ≤ vectorMeanPrivacyLog d ε δ) :
    let L := vectorMeanPrivacyScale n ε δ
    let J := vectorMeanPrivacyLog d ε δ
    let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / L ^ 2)
    (ENNReal.ofReal (ξ * (d : ℝ) * a / 192000000000000) ≤ vectorSignMinimaxRisk d n ε δ ∧
      vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (ξ * (d : ℝ) * a / 192000000000000) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * a)) ∧
    (ENNReal.ofReal (ξ * a / 192000000000000) ≤ vectorBallMinimaxRisk d n ε δ ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * a)) := by
  let L := vectorMeanPrivacyScale n ε δ
  let B := max 1 L
  let J := vectorMeanPrivacyLog d ε δ
  let a := min 1 (1 / (n : ℝ) + (d : ℝ) * J / L ^ 2)
  let C : ℝ := 192000000000000
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by positivity
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBd : B ≤ d := max_le hd1 hdL
  have ha : a ≤ 1 := min_le_left _ _
  have hCap : ξ * (d : ℝ) * a / C ≤ ξ * (d : ℝ) / C := by
    apply div_le_div_of_nonneg_right _ (by norm_num [C])
    exact mul_le_of_le_one_right (by positivity) ha
  have hDia : ENNReal.ofReal (ξ * (d : ℝ) / C) ≤ vectorSignMinimaxRisk d n ε δ := by
    by_cases hbig : 8000 ≤ d
    · have h := vectorSignMinimaxRisk_rareTypePacking_lower d n hbig hε hδ hL
      change ENNReal.ofReal ((d : ℝ) * min (d : ℝ) B *
        (if δ = 0 then min (d : ℝ) B else min (min (d : ℝ) B) (relativeGaussianLog ε δ)) /
        (C * B ^ 2)) ≤ _ at h
      rw [min_eq_right hBd] at h
      let K := if δ = 0 then B else min B (relativeGaussianLog ε δ)
      have hk : ξ * B ≤ K := by
        by_cases hz : δ = 0
        · simpa [K, hz] using mul_le_of_le_one_left hB.le hξ1
        · have hξB : ξ * B ≤ B := mul_le_of_le_one_left hB.le hξ1
          have hLog : ξ * B ≤ relativeGaussianLog ε δ := by
            exact hJ.trans (by simp [vectorMeanPrivacyLog, hz])
          simpa [K, hz] using le_min hξB hLog
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      change ξ * (d : ℝ) / C ≤ (d : ℝ) * B * K / (C * B^2)
      calc
        _ = (d : ℝ) * B * (ξ * B) / (C * B^2) := by
          have hBne := hB.ne'
          unfold C
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by unfold C; positivity)
    · have h := (vectorMinimaxRisk_transport_lower d n hd hε hδ).1
      have hd8 : (d : ℝ) ≤ 8000 := by exact_mod_cast (le_of_lt (lt_of_not_ge hbig))
      have hB2 : B^2 ≤ (8000 : ℝ)^2 := (sq_le_sq₀ hB.le (by norm_num)).mpr (hBd.trans hd8)
      have hden : 64 * B^2 ≤ C := by norm_num [C] at *; linarith
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      change ξ * (d : ℝ) / C ≤ (d : ℝ) / (64 * B^2)
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hdR.le hξ1) (by norm_num [C])).trans
        (div_le_div_of_nonneg_left hdR.le (by positivity) hden)
  have hs := (ENNReal.ofReal_le_ofReal hCap).trans hDia
  have hc := hs.trans (vectorSignMinimaxRisk_le_cube d n hε hδ)
  have hb : ENNReal.ofReal (ξ * a / C) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ (vectorSignMinimaxRisk_scaled_le_ball d n hd hε hδ)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ξ * (d : ℝ) * a / C) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hdR,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hdR.le)]
        congr 1
        have hdne := hdR.ne'
        field_simp
      _ ≤ _ := mul_le_mul_right hs _
  have hu := vectorMinimaxRisk_logRate_upper d n hd hn hε hε1 hδ hδ1 hL
  exact ⟨⟨hs, hu.1⟩, ⟨hc, hu.2.1⟩, ⟨hb, hu.2.2⟩⟩

/-- In the dimensions within any fixed factor of the effective budget,
the rare-type packing preserves the capped logarithmic privacy rate. -/
theorem vectorSignMinimaxRisk_logPrivacy_of_near_dimension
    (d n : ℕ) (hd : 0 < d) {C ε δ : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hL : 0 < vectorMeanPrivacyScale n ε δ)
    (hdL : (d : ℝ) ≤ C * max 1 (vectorMeanPrivacyScale n ε δ)) :
    let L := vectorMeanPrivacyScale n ε δ
    let J := vectorMeanPrivacyLog d ε δ
    ENNReal.ofReal ((d : ℝ) * min 1 ((d : ℝ) * J / L^2) /
      (192000000000000 * C^2)) ≤ vectorSignMinimaxRisk d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let A : ℝ := 192000000000000
  let R := vectorSignMinimaxRisk d n ε δ
  let g := min 1 ((d:ℝ)*J/L^2)
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hC2 : 1 ≤ C^2 := by
    have h := (sq_le_sq₀ zero_le_one hCpos.le).mpr hC
    simpa only [one_pow] using h
  have hA : 0 < A := by norm_num [A]
  have hAC : 0 < A*C^2 := mul_pos hA (sq_pos_of_pos hCpos)
  have hJ0 : 0 ≤ J := by
    unfold J vectorMeanPrivacyLog
    split_ifs
    · exact hd0
    · exact le_min hd0 (by unfold relativeGaussianLog; positivity)
  have hJd : J ≤ d := by
    unfold J vectorMeanPrivacyLog
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hnumer : (d:ℝ)*g ≤ d := by
    have h : g ≤ 1 := min_le_left _ _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hd0
  change ENNReal.ofReal ((d:ℝ)*g/(A*C^2)) ≤ R
  have htrans := (vectorMinimaxRisk_transport_lower d n hd hε hδ).1
  change ENNReal.ofReal ((d:ℝ)/(64*(max 1 L)^2)) ≤ R at htrans
  by_cases hL1 : 1 ≤ L
  · rw [max_eq_right hL1] at htrans
    by_cases hbig : 8000 ≤ d
    · let D := min (d:ℝ) L
      let K := if δ = 0 then D else min D (relativeGaussianLog ε δ)
      have hD0 : 0 ≤ D := le_min hd0 hL.le
      have hD : (d:ℝ) ≤ C*D := by
        unfold D
        rw [mul_min_of_nonneg _ _ hCpos.le]
        refine le_min (le_mul_of_one_le_left hd0 hC) ?_
        change (d:ℝ) ≤ C * max 1 L at hdL
        simpa only [max_eq_right hL1] using hdL
      have hK : J ≤ C*K := by
        by_cases hδ0 : δ = 0
        · simpa only [J, K, vectorMeanPrivacyLog, ite_eq_left hδ0] using hD
        · simp only [J, K, vectorMeanPrivacyLog, ite_eq_right hδ0]
          rw [mul_min_of_nonneg _ _ hCpos.le]
          exact min_le_min hD (le_mul_of_one_le_left
            (by unfold relativeGaussianLog; positivity) hC)
      have hDK : (d:ℝ)*J ≤ C^2*(D*K) := calc
        _ ≤ (C*D)*(C*K) := mul_le_mul hD hK hJ0 (mul_nonneg hCpos.le hD0)
        _ = _ := by ring
      have hmin : g ≤ C^2*(D*K)/L^2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right hDK (sq_nonneg L))
      have hpack := vectorSignMinimaxRisk_rareTypePacking_lower d n hbig hε hδ hL
      change ENNReal.ofReal ((d:ℝ)*min (d:ℝ) (max 1 L) *
        (if δ = 0 then min (d:ℝ) (max 1 L)
          else min (min (d:ℝ) (max 1 L)) (relativeGaussianLog ε δ)) /
        (A*(max 1 L)^2)) ≤ R at hpack
      rw [max_eq_right hL1] at hpack
      refine (ENNReal.ofReal_le_ofReal ?_).trans hpack
      change (d:ℝ)*g/(A*C^2) ≤ (d:ℝ)*D*K/(A*L^2)
      calc
        _ ≤ (d:ℝ)*(C^2*(D*K)/L^2)/(A*C^2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hd0) hAC.le
        _ = _ := by field_simp
    · have hd8 : (d:ℝ) ≤ 8000 := by exact_mod_cast (le_of_lt (lt_of_not_ge hbig))
      have hP : (d:ℝ)*J ≤ (64000000:ℝ) := by
        have h := mul_le_mul hd8 (hJd.trans hd8) hJ0 (show (0:ℝ) ≤ 8000 by norm_num)
        norm_num at h
        exact h
      have hDen : 64*((d:ℝ)*J) ≤ A*C^2 := by
        calc
          _ ≤ 64*(64000000:ℝ) := mul_le_mul_of_nonneg_left hP (by norm_num)
          _ ≤ A := by norm_num [A]
          _ ≤ _ := le_mul_of_one_le_right hA.le hC2
      have hRate : (d:ℝ)*J/L^2/(A*C^2) ≤ 1/(64*L^2) := by
        apply (div_le_div_iff₀ hAC (by positivity)).2
        calc
          _ = 64*((d:ℝ)*J) := by field_simp
          _ ≤ 1*(A*C^2) := by simpa only [one_mul] using hDen
      refine (ENNReal.ofReal_le_ofReal ?_).trans htrans
      calc
        _ ≤ (d:ℝ)*((d:ℝ)*J/L^2)/(A*C^2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hd0) hAC.le
        _ = (d:ℝ)*((d:ℝ)*J/L^2/(A*C^2)) := by ring
        _ ≤ (d:ℝ)*(1/(64*L^2)) := mul_le_mul_of_nonneg_left hRate hd0
        _ = _ := by ring
  · rw [max_eq_left (le_of_not_ge hL1)] at htrans
    have hDen : (64:ℝ) ≤ A*C^2 := (by norm_num [A] : (64:ℝ) ≤ A).trans
      (le_mul_of_one_le_right hA.le hC2)
    refine (ENNReal.ofReal_le_ofReal ?_).trans htrans
    calc
      _ ≤ (d:ℝ)/(A*C^2) := div_le_div_of_nonneg_right hnumer hAC.le
      _ ≤ (d:ℝ)/64 := div_le_div_of_nonneg_left hd0 (by norm_num) hDen
      _ = _ := by norm_num

end FormalDP
end
