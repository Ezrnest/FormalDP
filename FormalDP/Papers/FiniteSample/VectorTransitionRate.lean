import FormalDP.Papers.FiniteSample.VectorAdditiveRate
import FormalDP.Papers.FiniteSample.VectorMeaningfulReduction
import FormalDP.Papers.FiniteSample.VectorPackingRate
import FormalDP.Papers.FiniteSample.VectorPureRate

/-! Upper bounds for the transition profile in every dimension. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

/-- The common cube rate, divided by dimension. At pure budgets the
subsampling term is absent, corresponding to infinite subsampling cost. -/
def vectorTransitionRate (d n : ℕ) (ε δ : ℝ) : ℝ :=
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  min 1 (1 / (n : ℝ) + if δ = 0 then t else min t (((n : ℝ) * δ)⁻¹))

/-- The empirical-mean-only rate on the cube, divided by dimension. -/
def vectorEmpiricalMeanRate (d n : ℕ) (ε δ : ℝ) : ℝ :=
  min 1 (1 / (n : ℝ) + (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)

private theorem vectorTransitionRate_le_empiricalMeanRate (d n : ℕ) (ε δ : ℝ) :
    vectorTransitionRate d n ε δ ≤ vectorEmpiricalMeanRate d n ε δ := by
  unfold vectorTransitionRate vectorEmpiricalMeanRate
  apply min_le_min_left
  gcongr
  split_ifs
  · rfl
  · exact min_le_left _ _

/-- The upper half of the uniform transition rate on the sign cube, bounded
cube, and ball. The existing single-release calibrations cover both terms. -/
theorem vectorMinimaxRisk_transition_upper (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * vectorTransitionRate d n ε δ) ∧
    vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * vectorTransitionRate d n ε δ) ∧
    vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * vectorTransitionRate d n ε δ) := by
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  let s := ((n : ℝ) * δ)⁻¹
  have hlog := vectorMinimaxRisk_logRate_upper d n hd hn hε hε1 hδ hδ1 hL
  change vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * min 1 (1 / (n : ℝ) + t)) ∧
    vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * d * min 1 (1 / (n : ℝ) + t)) ∧
    vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2048 * min 1 (1 / (n : ℝ) + t)) at hlog
  change vectorSignMinimaxRisk d n ε δ ≤
      ENNReal.ofReal (2048 * d * min 1 (1 / (n : ℝ) + if δ = 0 then t else min t s)) ∧
    vectorCubeMinimaxRisk d n ε δ ≤
      ENNReal.ofReal (2048 * d * min 1 (1 / (n : ℝ) + if δ = 0 then t else min t s)) ∧
    vectorBallMinimaxRisk d n ε δ ≤
      ENNReal.ofReal (2048 * min 1 (1 / (n : ℝ) + if δ = 0 then t else min t s))
  by_cases hz : δ = 0
  · simpa only [hz, if_true] using hlog
  simp only [hz, if_false]
  rcases le_total t s with hts | hst
  · simpa only [min_eq_left hts] using hlog
  rw [min_eq_right hst]
  have hsub := vectorMinimaxRisk_subsampling_upper d n hn hε (lt_of_le_of_ne hδ (Ne.symm hz)) hδ1
  change vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * min 1 s) ∧
    vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * min 1 s) ∧
    vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * min 1 s) at hsub
  have hs0 : 0 ≤ min 1 s := le_min zero_le_one (by dsimp [s]; positivity)
  have hcap : min 1 s ≤ min 1 (1 / (n : ℝ) + s) :=
    min_le_min_left 1 (le_add_of_nonneg_left (by positivity))
  have hscale (b : ℝ) (hb : 0 ≤ b) :
      2 * b * min 1 s ≤ 2048 * b * min 1 (1 / (n : ℝ) + s) := by
    calc
      _ ≤ 2048 * b * min 1 s := by
        apply mul_le_mul_of_nonneg_right _ hs0
        exact mul_le_mul_of_nonneg_right (by norm_num) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (by positivity)
  have hc := ENNReal.ofReal_le_ofReal (hscale d (by positivity))
  refine ⟨hsub.1.trans hc, hsub.2.1.trans hc, hsub.2.2.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hscale 1 zero_le_one)

/-- Pure budgets use the same profile, with the dimension cap in the logarithmic factor. -/
theorem vectorMinimaxRisk_transition_pure_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε 0 / 32768) ≤ vectorSignMinimaxRisk d n ε 0 ∧
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε 0 / 32768) ≤ vectorCubeMinimaxRisk d n ε 0 ∧
    ENNReal.ofReal (vectorTransitionRate d n ε 0 / 32768) ≤ vectorBallMinimaxRisk d n ε 0 := by
  have h := vectorMinimaxRisk_pure_rate d n hd hn hε hε1
  simpa only [vectorTransitionRate, vectorMeanPrivacyLog, if_true, ← pow_two] using
    And.intro h.1.1 (And.intro h.2.1.1 h.2.2.1)

/-- The dimension-dominated part of the transition profile follows from
the logarithmic packing bound, for every admissible budget. -/
theorem vectorMinimaxRisk_transition_dimension_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdL : (d : ℝ) ≤ vectorMeanPrivacyScale n ε δ) :
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / 384000000000000) ≤
      vectorSignMinimaxRisk d n ε δ ∧
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / 384000000000000) ≤
      vectorCubeMinimaxRisk d n ε δ ∧
    ENNReal.ofReal (vectorTransitionRate d n ε δ / 384000000000000) ≤
      vectorBallMinimaxRisk d n ε δ := by
  have h := vectorMinimaxRisk_logRate_of_dimension_le d n hd hn hε hε1 hδ hδ1 hdL
  have hr := vectorTransitionRate_le_empiricalMeanRate d n ε δ
  have hc (b : ℝ) (hb : 0 ≤ b) :
      ENNReal.ofReal (b * vectorTransitionRate d n ε δ / 384000000000000) ≤
      ENNReal.ofReal (b * vectorEmpiricalMeanRate d n ε δ / 384000000000000) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr hb) (by positivity))
  have hd' := hc d (by positivity)
  have hb := hc 1 zero_le_one
  simp only [one_mul] at hb
  exact ⟨hd'.trans h.1.1, hd'.trans h.2.1.1, hb.trans h.2.2.1⟩

/-- The packing comparison covers dimensions within any fixed factor of the
effective budget or one, as required by the near-dimension branch of the revised proof. -/
theorem vectorMinimaxRisk_transition_nearDimension_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ C : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : 0 < vectorMeanPrivacyScale n ε δ) (hC : 1 ≤ C)
    (hnear : (d : ℝ) ≤ C * max 1 (vectorMeanPrivacyScale n ε δ)) :
    let K := 384000000000000 * C ^ 2
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / K) ≤ vectorSignMinimaxRisk d n ε δ ∧
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / K) ≤ vectorCubeMinimaxRisk d n ε δ ∧
    ENNReal.ofReal (vectorTransitionRate d n ε δ / K) ≤ vectorBallMinimaxRisk d n ε δ := by
  let D := 192000000000000 * C ^ 2
  let c := 1 / D
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 / 64 := by
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by dsimp [D]; nlinarith [sq_nonneg (C - 1)])
  have hpacking := vectorSignMinimaxRisk_logPrivacy_of_near_dimension
    d n hd hC hε hδ hL hnear
  have hprivate : ENNReal.ofReal (c * ((d : ℝ) * min 1
      ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2))) ≤
      vectorSignMinimaxRisk d n ε δ := by
    convert hpacking using 2
    dsimp [c, D]; ring
  have h := vectorMinimaxRisk_logRate_from_privacy d n hd hn hε hε1 hδ hδ1 hL hc hc1 hprivate
  let K := 384000000000000 * C ^ 2
  have hcoe (b : ℝ) (hb : 0 ≤ b) :
      ENNReal.ofReal (b * vectorTransitionRate d n ε δ / K) ≤
      ENNReal.ofReal (c / 2 * (b * vectorEmpiricalMeanRate d n ε δ)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show c / 2 * (b * vectorEmpiricalMeanRate d n ε δ) =
      b * vectorEmpiricalMeanRate d n ε δ / K by dsimp [c, D, K]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (vectorTransitionRate_le_empiricalMeanRate d n ε δ) hb) (by dsimp [K]; positivity)
  have hc' := hcoe d (by positivity)
  have hb' := hcoe 1 zero_le_one
  simp only [one_mul] at hb'
  exact ⟨hc'.trans h.1.1, hc'.trans h.2.1.1, hb'.trans h.2.2.1⟩

/-- Additive-dominated budgets give (J=1) and (N\delta\le\Lambda\le2N\delta).
The additive lower bound then controls the transition profile. -/
theorem vectorMinimaxRisk_transition_additive_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hdom : Real.exp ε - 1 ≤ δ) :
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / 256) ≤ vectorSignMinimaxRisk d n ε δ ∧
    ENNReal.ofReal ((d : ℝ) * vectorTransitionRate d n ε δ / 256) ≤ vectorCubeMinimaxRisk d n ε δ ∧
    ENNReal.ofReal (vectorTransitionRate d n ε δ / 256) ≤ vectorBallMinimaxRisk d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  let s := (n : ℝ) * δ
  let t := (d : ℝ) / L ^ 2
  let a := 1 / L * min 1 ((d : ℝ) / L)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := mul_pos hn' hδ
  have hε' : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hLlo : s ≤ L := by
    dsimp [s, L, vectorMeanPrivacyScale]
    gcongr
    linarith
  have hLhi : L ≤ 2 * s := by
    dsimp [s, L, vectorMeanPrivacyScale]
    rw [show 2 * ((n : ℝ) * δ) = (n : ℝ) * (δ + δ) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hn'.le
  have hL : 0 < L := hs.trans_le hLlo
  have hJ : vectorMeanPrivacyLog d ε δ = 1 := by
    have hx : (Real.exp ε - 1) / δ ≤ 1 := (div_le_one₀ hδ).mpr hdom
    have hlog : Real.log ((Real.exp ε - 1) / δ) ≤ 0 :=
      Real.log_nonpos (div_nonneg hε' hδ.le) hx
    simp [vectorMeanPrivacyLog, relativeGaussianLog, hδ.ne', max_eq_left hlog, min_eq_right hd']
  have ha : a = min (1 / L) t := by
    rw [show a = (1 / L) * min 1 ((d : ℝ) / L) by rfl, mul_min_of_nonneg _ _ (by positivity), mul_one]
    congr 1
    dsimp [t]
    ring
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcompare : min t s⁻¹ ≤ 2 * a := by
    rw [ha, mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · calc
        _ ≤ s⁻¹ := min_le_right _ _
        _ ≤ 2 * (1 / L) := by
          field_simp
          simpa only [mul_comm s] using hLhi
    · exact (min_le_left _ _).trans (by linarith)
  have hcap : vectorTransitionRate d n ε δ ≤ 2 * min 1 (1 / (n : ℝ) + a) := by
    unfold vectorTransitionRate
    simp only [hδ.ne', if_false, hJ, mul_one]
    change min 1 (1 / (n : ℝ) + min t s⁻¹) ≤ _
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ?_
    exact (min_le_right _ _).trans (by linarith only [hcompare, show 0 ≤ 1 / (n : ℝ) by positivity])
  have h := vectorMinimaxRisk_additive_rate d n hd hn hε hδ hδ1 hdom
  have hc (b : ℝ) (hb : 0 ≤ b) :
      ENNReal.ofReal (b * vectorTransitionRate d n ε δ / 256) ≤
      ENNReal.ofReal (b * min 1 (1 / (n : ℝ) + a) / 128) := by
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_left hcap hb]
  have hc' := hc d (by positivity)
  have hb := hc 1 zero_le_one
  simp only [one_mul] at hb
  exact ⟨hc'.trans h.1.1, hc'.trans h.2.1.1, hb.trans h.2.2.1⟩

/-- Including the sampling floor and diameter cap changes the ratio of the
two privacy profiles by at most a factor of two. -/
private theorem vectorMeanProfile_ratio {x t b : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hb : 0 < b) (hxb : x ≤ b⁻¹) :
    let all := min 1 (x + min t b⁻¹)
    let mean := min 1 (x + t)
    let gap := max 1 (b * min 1 t)
    gap * all ≤ 2 * mean ∧ mean ≤ 2 * (gap * all) := by
  dsimp only
  rcases le_total t b⁻¹ with hts | hst
  · have hbt : b * t ≤ 1 := by
      simpa only [mul_inv_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left hts hb.le
    have hk : b * min 1 t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans hbt
    rw [min_eq_left hts, max_eq_left hk, one_mul]
    exact ⟨by linarith [le_min zero_le_one (add_nonneg hx.le ht)],
      by linarith [le_min zero_le_one (add_nonneg hx.le ht)]⟩
  rw [min_eq_right hst]
  rcases le_total b 1 with hb1 | h1b
  · have hbi : 1 ≤ b⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hb).mpr (by simpa using hb1)
    have hk : b * min 1 t ≤ 1 := (mul_le_of_le_one_right hb.le (min_le_left _ _)).trans hb1
    rw [max_eq_left hk, min_eq_left (by linarith), min_eq_left (by linarith), one_mul]
    norm_num
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1b
  have hmin : b⁻¹ ≤ min 1 t := le_min hbi hst
  have hk : 1 ≤ b * min 1 t := by
    simpa only [mul_inv_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left hmin hb.le
  rw [max_eq_right hk]
  have haLo : b⁻¹ ≤ min 1 (x + b⁻¹) :=
    le_min hbi (le_add_of_nonneg_left hx.le)
  have haHi : min 1 (x + b⁻¹) ≤ 2 * b⁻¹ := (min_le_right _ _).trans (by linarith)
  have hmLo : min 1 t ≤ min 1 (x + t) :=
    min_le_min_left _ (le_add_of_nonneg_left hx.le)
  have hmHi : min 1 (x + t) ≤ 2 * min 1 t := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min ((min_le_left _ _).trans (by norm_num))
      ((min_le_right _ _).trans (by linarith))
  have hi (c : ℝ) : (b * c) * b⁻¹ = c := by
    rw [mul_comm b, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  have hcoeff : 0 ≤ b * min 1 t := mul_nonneg hb.le (le_min zero_le_one ht)
  constructor
  · calc
      _ ≤ (b * min 1 t) * (2 * b⁻¹) := mul_le_mul_of_nonneg_left haHi hcoeff
      _ = 2 * min 1 t := by rw [mul_left_comm, hi]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmLo (by norm_num)
  · calc
      _ ≤ 2 * min 1 t := hmHi
      _ = 2 * ((b * min 1 t) * b⁻¹) := by rw [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haLo hcoeff) (by norm_num)

/-- The profile ratio in the empirical-mean loss criterion, before introducing
the minimax comparison constants. All inverse factors are positive. -/
theorem vectorEmpiricalMeanRate_ratio (d n : ℕ) (hn : 0 < n) (ε : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let gap := max 1 (min ((n : ℝ) * δ)
      ((d : ℝ) * ((n : ℝ) * δ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2))
    gap / 2 ≤ vectorEmpiricalMeanRate d n ε δ / vectorTransitionRate d n ε δ ∧
      vectorEmpiricalMeanRate d n ε δ / vectorTransitionRate d n ε δ ≤ 2 * gap := by
  let b := (n : ℝ) * δ
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < b := mul_pos hn' hδ
  have ht : 0 ≤ t := by
    dsimp [t]
    apply div_nonneg (mul_nonneg (by positivity) _) (sq_nonneg _)
    rw [vectorMeanPrivacyLog, ite_eq_right hδ.ne']
    exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have hxb : 1 / (n : ℝ) ≤ b⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hn' hb).mpr
    dsimp [b]
    simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hδ1 hn'.le
  have hprofile := vectorMeanProfile_ratio (one_div_pos.mpr hn') ht hb hxb
  dsimp only at hprofile ⊢
  have he : b * min 1 t =
      min ((n : ℝ) * δ) ((d : ℝ) * ((n : ℝ) * δ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2) := by
    rw [mul_min_of_nonneg _ _ hb.le, mul_one]
    congr 1
    dsimp [t, b]; ring
  rw [← he]
  unfold vectorEmpiricalMeanRate vectorTransitionRate
  simp only [ite_eq_right hδ.ne']
  change _ / 2 ≤ min 1 (1 / (n : ℝ) + t) / min 1 (1 / (n : ℝ) + min t b⁻¹) ∧ _
  have hall : 0 < min 1 (1 / (n : ℝ) + min t b⁻¹) :=
    lt_min zero_lt_one (add_pos_of_pos_of_nonneg (by positivity) (le_min ht (inv_nonneg.mpr hb.le)))
  constructor
  · apply (le_div_iff₀ hall).mpr
    linarith only [hprofile.1, show (max 1 (b * min 1 t) / 2) *
      min 1 (1 / (n : ℝ) + min t b⁻¹) =
      (max 1 (b * min 1 t) * min 1 (1 / (n : ℝ) + min t b⁻¹)) / 2 by ring]
  · apply (div_le_iff₀ hall).mpr
    simpa only [mul_assoc] using hprofile.2

/-- Transfer matching profile bounds to the ratio of the two cube risks.
An application to a mechanism class supplies the bounds on its actual risk. -/
theorem vectorEmpiricalMeanRisk_ratio_of_matching_rates (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (ε : ℝ) {δ cLow cHigh rMean rAll : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLow : 0 < cLow) (hHigh : 0 < cHigh)
    (hMeanLow : cLow * ((d : ℝ) * vectorEmpiricalMeanRate d n ε δ) ≤ rMean)
    (hMeanHigh : rMean ≤ cHigh * ((d : ℝ) * vectorEmpiricalMeanRate d n ε δ))
    (hAllLow : cLow * ((d : ℝ) * vectorTransitionRate d n ε δ) ≤ rAll)
    (hAllHigh : rAll ≤ cHigh * ((d : ℝ) * vectorTransitionRate d n ε δ)) :
    let gap := max 1 (min ((n : ℝ) * δ)
      ((d : ℝ) * ((n : ℝ) * δ) * vectorMeanPrivacyLog d ε δ /
        vectorMeanPrivacyScale n ε δ ^ 2))
    cLow / (2 * cHigh) * gap ≤ rMean / rAll ∧
      rMean / rAll ≤ (2 * cHigh / cLow) * gap := by
  let a := vectorTransitionRate d n ε δ
  let b := vectorEmpiricalMeanRate d n ε δ
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by
    unfold a vectorTransitionRate
    simp only [hδ.ne', if_false]
    apply lt_min zero_lt_one
    apply add_pos_of_pos_of_nonneg (by positivity)
    apply le_min _ (by positivity)
    apply div_nonneg (mul_nonneg hd0.le _) (sq_nonneg _)
    rw [vectorMeanPrivacyLog, ite_eq_right hδ.ne']
    exact le_min hd0.le (by unfold relativeGaussianLog; positivity)
  have hb : 0 < b := ha.trans_le (vectorTransitionRate_le_empiricalMeanRate d n ε δ)
  have hAll : 0 < rAll := (mul_pos hLow (mul_pos hd0 ha)).trans_le hAllLow
  have hRatio := vectorEmpiricalMeanRate_ratio d n hn ε hδ hδ1
  let gap := max 1 (min ((n : ℝ) * δ)
    ((d : ℝ) * ((n : ℝ) * δ) * vectorMeanPrivacyLog d ε δ /
      vectorMeanPrivacyScale n ε δ ^ 2))
  change gap / 2 ≤ b / a ∧ b / a ≤ 2 * gap at hRatio
  have hMean : 0 ≤ rMean := (mul_pos hLow (mul_pos hd0 hb)).le.trans hMeanLow
  have hleft : (cLow / cHigh) * (b / a) ≤ rMean / rAll := by
    calc
      _ = (cLow * ((d : ℝ) * b)) / (cHigh * ((d : ℝ) * a)) := by field_simp
      _ ≤ rMean / rAll := div_le_div₀ hMean hMeanLow hAll hAllHigh
  have hright : rMean / rAll ≤ (cHigh / cLow) * (b / a) := by
    calc
      _ ≤ (cHigh * ((d : ℝ) * b)) / (cLow * ((d : ℝ) * a)) :=
        div_le_div₀ (by positivity) hMeanHigh (by positivity) hAllLow
      _ = _ := by field_simp
  change cLow / (2 * cHigh) * gap ≤ _ ∧ _ ≤ (2 * cHigh / cLow) * gap
  constructor
  · have h := mul_le_mul_of_nonneg_left hRatio.1 (div_nonneg hLow.le hHigh.le)
    exact le_trans (by convert h using 1; ring) hleft
  · have h := mul_le_mul_of_nonneg_left hRatio.2 (div_nonneg hHigh.le hLow.le)
    exact hright.trans (by convert h using 1; ring)

end FormalDP
