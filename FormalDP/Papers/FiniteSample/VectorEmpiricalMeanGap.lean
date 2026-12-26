import FormalDP.Papers.FiniteSample.VectorTransitionRate
import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanHighDefect

/-! Comparing empirical-mean and unrestricted rates, including `δ` near one. -/

noncomputable section
open scoped ENNReal
namespace FormalDP

/-- The sharp restricted-mechanism profile, divided by dimension on the cube. -/
def vectorEmpiricalMeanSharpRate (d n : ℕ) (ε δ : ℝ) : ℝ :=
  max (1 / (n : ℝ)) ((1 - δ) *
    min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2))

/-- The cost factor for retaining only the empirical mean. The zero budget
and pure DP conventions are already expressed by the factor (N\delta). -/
def vectorEmpiricalMeanLossFactor (d n : ℕ) (ε δ : ℝ) : ℝ :=
  max 1 ((1 - δ) * min ((n : ℝ) * δ) ((d : ℝ) * ((n : ℝ) * δ) *
    vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2))

private theorem vectorEmpiricalMeanSharpRate_algebra {b t s g : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hbs : b ≤ s) (ht : 0 ≤ t)
    (hg1 : g ≤ 1) :
    let a := min 1 (b + min t s)
    let v := min 1 t
    let m := max b (g * v)
    let gap := max 1 (g * v / s)
    m ≤ gap * a ∧ gap * a ≤ 2 * max a m := by
  dsimp only
  let v := min 1 t
  let a := min 1 (b + min t s)
  let m := max b (g * v)
  let gap := max 1 (g * v / s)
  change m ≤ gap * a ∧ gap * a ≤ 2 * max a m
  have hs : 0 < s := hb.trans_le hbs
  have hv : 0 ≤ v := le_min zero_le_one ht
  by_cases h : v ≤ s
  · have hag : gap = 1 := by
      apply max_eq_left
      apply (div_le_one₀ hs).mpr
      exact (mul_le_of_le_one_left hv hg1).trans h
    have hbA : b ≤ a := by
      apply le_min hb1
      exact le_add_of_nonneg_right (le_min ht hs.le)
    have hvA : v ≤ a :=
      le_min (min_le_left _ _) ((le_min (min_le_right _ _) h).trans
        (le_add_of_nonneg_left hb.le))
    rw [hag, one_mul]
    refine ⟨max_le hbA ((mul_le_of_le_one_left hv hg1).trans hvA), ?_⟩
    have ha : 0 ≤ a := hb.le.trans hbA
    linarith [le_max_left a m]
  · have h : s ≤ v := le_of_lt (lt_of_not_ge h)
    have hst : s ≤ t := h.trans (min_le_right _ _)
    have hsa : s ≤ a := by
      unfold a
      rw [min_eq_right hst]
      exact le_min (h.trans (min_le_left _ _)) (le_add_of_nonneg_left hb.le)
    have ha2 : a ≤ 2 * s := by
      unfold a
      rw [min_eq_right hst]
      exact (min_le_right _ _).trans (by linarith)
    have hgap : 0 ≤ gap := zero_le_one.trans (le_max_left _ _)
    have he : gap * s = max s (g * v) := by
      dsimp [gap]
      rw [max_mul_of_nonneg _ _ hs.le, one_mul, div_mul_cancel₀ _ hs.ne']
    have hm : m ≤ max s (g * v) := max_le_max hbs le_rfl
    have hh : max s (g * v) ≤ max a m :=
      max_le_max hsa (le_max_right _ _)
    refine ⟨hm.trans ?_, ?_⟩
    · rw [← he]
      exact mul_le_mul_of_nonneg_left hsa hgap
    · calc
        _ ≤ gap * (2 * s) := mul_le_mul_of_nonneg_left ha2 hgap
        _ = 2 * (gap * s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (he ▸ hh) (by norm_num)

/-- Both finite-sample profiles imply the revised cost factor up to constants
once the included unrestricted class supplies its baseline comparison. -/
theorem vectorEmpiricalMeanSharpRate_compare (d n : ℕ) (hn : 0 < n)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let a := vectorTransitionRate d n ε δ
    let m := vectorEmpiricalMeanSharpRate d n ε δ
    let g := vectorEmpiricalMeanLossFactor d n ε δ
    m ≤ g * a ∧ g * a ≤ 2 * max a m := by
  let b := 1 / (n : ℝ)
  let s := ((n : ℝ) * δ)⁻¹
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < b := one_div_pos.mpr hn0
  have hb1 : b ≤ 1 := (div_le_one₀ hn0).mpr hn1
  have hbs : b ≤ s := by
    dsimp [b,s]
    rw [← one_div]
    apply (div_le_div_iff₀ hn0 (mul_pos hn0 hδ)).mpr
    simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hδ1 hn0.le
  have ht : 0 ≤ t := by
    dsimp [t]
    apply div_nonneg (mul_nonneg (by positivity) _) (sq_nonneg _)
    rw [vectorMeanPrivacyLog, ite_eq_right hδ.ne']
    exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have he : (1 - δ) * min 1 t / s = (1 - δ) *
      min ((n : ℝ) * δ) ((d : ℝ) * ((n : ℝ) * δ) *
        vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2) := by
    have hm : 0 ≤ (n : ℝ) * δ := mul_nonneg hn0.le hδ.le
    calc
      _ = (1 - δ) * (((n : ℝ) * δ) * min 1 t) := by
        simp only [s, div_inv_eq_mul]
        ring
      _ = _ := by
        rw [mul_min_of_nonneg _ _ hm, mul_one]
        rw [show ((n : ℝ) * δ) * t = (d : ℝ) * ((n : ℝ) * δ) *
          vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2 by dsimp [t]; ring]
  have h := vectorEmpiricalMeanSharpRate_algebra (g := 1 - δ) hb hb1 hbs ht
    (by linarith)
  dsimp only at h ⊢
  rw [he] at h
  simpa only [vectorTransitionRate, ite_eq_right hδ.ne', vectorEmpiricalMeanSharpRate,
    vectorEmpiricalMeanLossFactor] using h

/-- The bounded-away-from-one calculation suffices on the lower half
of the additive budget range with a universal conversion constant. -/
theorem vectorEmpiricalMeanSharpRate_compare_fixed (d n : ℕ) (hn : 0 < n)
    (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    vectorEmpiricalMeanSharpRate d n ε δ ≤ vectorEmpiricalMeanRate d n ε δ ∧
    vectorEmpiricalMeanRate d n ε δ ≤ 3 * vectorEmpiricalMeanSharpRate d n ε δ := by
  let b := 1 / (n : ℝ)
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (div_le_one₀ hn0).mpr (by exact_mod_cast hn)
  have ht : 0 ≤ t := by
    dsimp [t]
    apply div_nonneg (mul_nonneg (by positivity) _) (sq_nonneg _)
    unfold vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have hgv : (1 - δ) * min 1 t ≤ min 1 t :=
    mul_le_of_le_one_left (le_min zero_le_one ht) (by linarith)
  change max b ((1 - δ) * min 1 t) ≤ min 1 (b + t) ∧
    min 1 (b + t) ≤ 3 * max b ((1 - δ) * min 1 t)
  constructor
  · apply max_le
    · exact le_min hb1 (le_add_of_nonneg_right ht)
    · exact hgv.trans (min_le_min_left _ (le_add_of_nonneg_left hb0))
  · have hcap : min 1 (b + t) ≤ b + min 1 t := by
      rcases le_total t 1 with h | h
      · rw [min_eq_right h]; exact min_le_right _ _
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_of_nonneg_left hb0)
    have hcoef : min 1 t ≤ 2 * max b ((1 - δ) * min 1 t) := calc
      _ ≤ (2 * (1 - δ)) * min 1 t :=
        le_mul_of_one_le_left (le_min zero_le_one ht) (by linarith)
      _ = 2 * ((1 - δ) * min 1 t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    linarith only [hcap, hcoef, le_max_left b ((1 - δ) * min 1 t)]

/-- Up to constants, the high-allowance rate uses (d/N^2) as the uncapped
privacy term. The equivalence is uniform up to the additive endpoint. -/
theorem vectorEmpiricalMeanSharpRate_compare_large (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 1 / 2 ≤ δ) (hδ1 : δ ≤ 1) :
    let q := max (1 / (n : ℝ)) ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ)^2))
    vectorEmpiricalMeanSharpRate d n ε δ ≤ 16 * q ∧
      q ≤ 9 * vectorEmpiricalMeanSharpRate d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let b := 1 / (n : ℝ)
  let g := 1 - δ
  let t := (d : ℝ) / (n : ℝ)^2
  let u := (d : ℝ) * J / L^2
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hδ0 : 0 < δ := by linarith
  have ha0 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have ha2 : Real.exp ε - 1 ≤ 2 := by
    linarith [Real.exp_le_exp.mpr hε1, Real.exp_one_lt_three]
  have hL1 : (n : ℝ) / 2 ≤ L := by
    dsimp [L, vectorMeanPrivacyScale]
    nlinarith only [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ Real.exp ε - 1 + δ by linarith) hn0.le]
  have hL3 : L ≤ 3 * (n : ℝ) := by
    dsimp [L, vectorMeanPrivacyScale]
    nlinarith only [mul_le_mul_of_nonneg_left (show Real.exp ε - 1 + δ ≤ 3 by linarith) hn0.le]
  have hL0 : 0 < L := (by positivity : 0 < (n : ℝ) / 2).trans_le hL1
  have hJ1 : 1 ≤ J := by
    unfold J vectorMeanPrivacyLog
    rw [ite_eq_right hδ0.ne']
    apply le_min hd1
    unfold relativeGaussianLog
    exact le_add_of_nonneg_right (le_max_left _ _)
  have hJ4 : J ≤ 4 := by
    unfold J vectorMeanPrivacyLog
    rw [ite_eq_right hδ0.ne']
    refine (min_le_right _ _).trans ?_
    have h := (div_le_iff₀ hδ0).mpr (show Real.exp ε - 1 ≤ 4 * δ by linarith)
    have hlog : Real.log ((Real.exp ε - 1) / δ) ≤ 3 := by
      rcases ha0.eq_or_lt with hz | hp
      · simp [← hz]
      · exact (Real.log_le_sub_one_of_pos (div_pos hp hδ0)).trans (by linarith)
    unfold relativeGaussianLog
    linarith only [max_le (by norm_num : (0 : ℝ) ≤ 3) hlog]
  have hbound1 : u ≤ 16 * t := by
    have he : 16 * t = ((d : ℝ) * 4) / ((n : ℝ) / 2)^2 := by dsimp [t]; ring
    rw [he]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ4 (by positivity))
      (by positivity) ((sq_le_sq₀ (by positivity) hL0.le).mpr hL1)
  have hbound2 : t ≤ 9 * u := by
    have he : t / 9 = (d : ℝ) / (3 * (n : ℝ)) ^ 2 := by dsimp [t]; ring
    have hnum : (d : ℝ) ≤ (d : ℝ) * J := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg d))
    have h : (d : ℝ) / (3 * (n : ℝ)) ^ 2 ≤ u :=
      div_le_div₀ (by positivity) hnum (by positivity)
        ((sq_le_sq₀ hL0.le (by positivity)).mpr hL3)
    rw [← he] at h
    linarith
  have cap {x y c : ℝ} (hc : 1 ≤ c) (hxy : x ≤ c*y) : min 1 x ≤ c * min 1 y := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hc)]
    refine le_min ?_ ((min_le_right _ _).trans hxy)
    simpa only [mul_one] using (min_le_left (1 : ℝ) x).trans hc
  have profile {x y c : ℝ} (hc : 1 ≤ c) (hxy : x ≤ c*y) :
      max b (g * min 1 x) ≤ c * max b (g * min 1 y) := by
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    rw [mul_max_of_nonneg _ _ hc0]
    apply max_le_max
    · exact le_mul_of_one_le_left (by dsimp [b]; positivity) hc
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cap hc hxy) (sub_nonneg.mpr hδ1)
  exact ⟨profile (by norm_num) hbound1, profile (by norm_num) hbound2⟩

/-- The revised risk ratio follows from matching actual risk comparisons.
The lower half uses inclusion of the unrestricted class, even at `δ → 1`. -/
theorem vectorEmpiricalMeanSharpRisk_ratio_of_matching_rates (d n : ℕ) (hn : 0 < n) (ε : ℝ)
    {δ l h rAll rMean : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hl : 0 < l) (hh : 0 < h)
    (hAllLow : l * vectorTransitionRate d n ε δ ≤ rAll)
    (hAllHigh : rAll ≤ h * vectorTransitionRate d n ε δ)
    (hMeanLow : l * vectorEmpiricalMeanSharpRate d n ε δ ≤ rMean)
    (hMeanHigh : rMean ≤ h * vectorEmpiricalMeanSharpRate d n ε δ)
    (hInclude : rAll ≤ rMean) :
    let g := vectorEmpiricalMeanLossFactor d n ε δ
    l / (2 * h) * g ≤ rMean / rAll ∧ rMean / rAll ≤ (h / l) * g := by
  let a := vectorTransitionRate d n ε δ
  let m := vectorEmpiricalMeanSharpRate d n ε δ
  let g := vectorEmpiricalMeanLossFactor d n ε δ
  have hg0 : 0 ≤ g := zero_le_one.trans (le_max_left _ _)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < m := (one_div_pos.mpr hn0).trans_le (le_max_left _ _)
  have hcmp : m ≤ g * a ∧ g * a ≤ 2 * max a m := by
    rcases hδ.eq_or_lt with hz | hp
    · subst δ
      have hg : g = 1 := by simp [g, vectorEmpiricalMeanLossFactor]
      have ha : a = vectorEmpiricalMeanRate d n ε 0 := by
        simp [a, vectorTransitionRate, vectorEmpiricalMeanRate]
      rw [hg, one_mul]
      refine ⟨?_, ?_⟩
      · rw [ha]
        exact (vectorEmpiricalMeanSharpRate_compare_fixed d n hn ε (by norm_num) (by norm_num)).1
      · have ha0 : 0 ≤ a := by
          simp [a, vectorTransitionRate, vectorMeanPrivacyLog]
          positivity
        linarith [le_max_left a m]
    · exact vectorEmpiricalMeanSharpRate_compare d n hn ε hp hδ1
  have ha : 0 < a := pos_of_mul_pos_right (hm.trans_le hcmp.1) hg0
  have hA : 0 < rAll := (mul_pos hl ha).trans_le hAllLow
  have hLow : l * max a m ≤ rMean := by
    rw [mul_max_of_nonneg _ _ hl.le]
    exact max_le (hAllLow.trans hInclude) hMeanLow
  change l / (2 * h) * g ≤ _ ∧ _ ≤ h / l * g
  constructor
  · apply (le_div_iff₀ hA).mpr
    calc
      _ ≤ (l / (2 * h) * g) * (h * a) :=
        mul_le_mul_of_nonneg_left hAllHigh (mul_nonneg (by positivity) hg0)
      _ = (l / 2) * (g * a) := by field_simp
      _ ≤ (l / 2) * (2 * max a m) := mul_le_mul_of_nonneg_left hcmp.2 (by positivity)
      _ = l * max a m := by ring
      _ ≤ _ := hLow
  · apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ h * m := hMeanHigh
      _ ≤ h * (g * a) := mul_le_mul_of_nonneg_left hcmp.1 hh.le
      _ = (h / l * g) * (l * a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hAllLow (mul_nonneg (by positivity) hg0)

/-- The empirical-mean risk bounds hold with uniform
constants over the three domains for every `δ<1`. -/
theorem vectorEmpiricalMeanMinimaxRisk_sharpRate :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let a := vectorEmpiricalMeanSharpRate d n ε δ
      let Rs := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
      let Rc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ
      let Rb := vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ
      (ENNReal.ofReal (c * d * a) ≤ Rs ∧ Rs ≤ ENNReal.ofReal (6144 * d * a)) ∧
      (ENNReal.ofReal (c * d * a) ≤ Rc ∧ Rc ≤ ENNReal.ofReal (6144 * d * a)) ∧
      (ENNReal.ofReal (c * a) ≤ Rb ∧ Rb ≤ ENNReal.ofReal (6144 * a)) := by
  obtain ⟨c, hc, hLower⟩ := vectorSignEmpiricalMeanMinimaxRisk_revisedRate_lower
  refine ⟨c, hc, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1 hL
  let a := vectorEmpiricalMeanSharpRate d n ε δ
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ 1 / (n : ℝ)).trans (le_max_left _ _)
  have hs : ENNReal.ofReal (c * (d : ℝ) * a) ≤
      vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ :=
    hLower d n hd hn ε δ hε hε1 hδ hδ1 hL
  have hcu := hs.trans (vectorSignEmpiricalMeanMinimaxRisk_le_cube d n hε hδ)
  have hb : ENNReal.ofReal (c * a) ≤
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ := by
    refine le_trans ?_ (vectorSignEmpiricalMeanMinimaxRisk_scaled_le_ball d n hd hε hδ)
    calc
      _ = (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (c * d * a) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hd0,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hd0.le)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hs _
  have hupper : vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ ≤
      ENNReal.ofReal (6144 * d * a) ∧
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ ≤
        ENNReal.ofReal (6144 * d * a) ∧
      vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ ≤
        ENNReal.ofReal (6144 * a) := by
    by_cases hhalf : δ ≤ 1 / 2
    · have h := vectorEmpiricalMeanMinimaxRisk_logRate_upper d n hd hn hε hε1 hδ hδ1.le hL
      let q := vectorEmpiricalMeanRate d n ε δ
      have hq : q ≤ 3 * a := (vectorEmpiricalMeanSharpRate_compare_fixed d n hn ε hδ hhalf).2
      have hc' (b : ℝ) (hb0 : 0 ≤ b) : ENNReal.ofReal (2048 * b * q) ≤ ENNReal.ofReal (6144 * b * a) := by
        apply ENNReal.ofReal_le_ofReal
        linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 2048 * b by positivity)]
      have hd' := hc' d hd0.le
      have hb' := hc' 1 zero_le_one
      simp only [mul_one] at hb'
      exact ⟨h.1.trans hd', h.2.1.trans hd', h.2.2.trans hb'⟩
    · have h := vectorEmpiricalMeanMinimaxRisk_largeDefect_upper d n hd hn hε (le_of_not_ge hhalf) hδ1.le
      let q := max (1 / (n : ℝ)) ((1 - δ) * min 1 ((d : ℝ) / (n : ℝ)^2))
      have hq : q ≤ 9 * a :=
        (vectorEmpiricalMeanSharpRate_compare_large d n hd hn hε hε1 (le_of_not_ge hhalf) hδ1.le).2
      have hc' (b : ℝ) (hb0 : 0 ≤ b) : ENNReal.ofReal (258 * b * q) ≤ ENNReal.ofReal (6144 * b * a) := by
        apply ENNReal.ofReal_le_ofReal
        linarith only [mul_le_mul_of_nonneg_left hq
          (show 0 ≤ 258 * b by positivity), mul_nonneg hb0 ha0]
      have hd' := hc' d hd0.le
      have hb' := hc' 1 zero_le_one
      simp only [mul_one] at hb'
      exact ⟨h.1.trans hd', h.2.1.trans hd', h.2.2.trans hb'⟩
  exact ⟨⟨hs,hupper.1⟩, ⟨hcu,hupper.2.1⟩, ⟨hb,hupper.2.2⟩⟩

/-- At simultaneous zero budgets both mechanism classes have the same risk on
each full record domain, so the risk ratio is exactly one. -/
theorem vectorEmpiricalMeanMinimaxRisk_eq_unrestricted_zero (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΛ : vectorMeanPrivacyScale n ε δ = 0) :
    vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ =
        vectorSignMinimaxRisk d n ε δ ∧
    vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ =
        vectorCubeMinimaxRisk d n ε δ ∧
    vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ =
        vectorBallMinimaxRisk d n ε δ := by
  have h := vectorMinimaxRisk_zero_scale d n hd hn hε hδ hΛ
  have hs := vectorEmpiricalMeanMinimaxRisk_le_radius (n := n) (vectorSignRecordValue (d := d))
    (Real.sqrt_nonneg (d : ℝ)) (fun x => (vectorSignRecordValue_norm x).le) hε hδ
  have hc := vectorEmpiricalMeanMinimaxRisk_le_radius (n := n) (fun x : VectorCubeRecord d => x.val)
    (Real.sqrt_nonneg (d : ℝ)) vectorCubeRecord_norm_le hε hδ
  have hb := vectorEmpiricalMeanMinimaxRisk_le_radius (n := n) (fun x : VectorBallRecord d => x.val)
    (r := 1) zero_le_one (fun x => x.property) hε hδ
  rw [Real.sq_sqrt (Nat.cast_nonneg d), ENNReal.ofReal_natCast, ← h.1] at hs
  rw [Real.sq_sqrt (Nat.cast_nonneg d), ENNReal.ofReal_natCast, ← h.2.1] at hc
  have hb' : vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ ≤
      vectorBallMinimaxRisk d n ε δ := by
    rw [h.2.2]
    simpa using hb
  exact ⟨le_antisymm hs (vectorMeanMinimaxRisk_le_empiricalMean _ n ε δ),
    le_antisymm hc (vectorMeanMinimaxRisk_le_empiricalMean _ n ε δ),
    le_antisymm hb' (vectorMeanMinimaxRisk_le_empiricalMean _ n ε δ)⟩

end FormalDP
