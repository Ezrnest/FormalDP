import FormalDP.Papers.FiniteSample.VectorTransitionLower
import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanGap

/-! Minimax risk ratios for empirical-mean and unrestricted releases. -/

open Filter Set
open scoped ENNReal

noncomputable section

namespace FormalDP

private theorem vectorTransitionRate_pos (d n : ℕ) (hn : 0 < n) (ε δ : ℝ) (hδ : 0 ≤ δ) :
    0 < vectorTransitionRate d n ε δ := by
  have hJ : 0 ≤ vectorMeanPrivacyLog d ε δ := by
    unfold vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have ht : 0 ≤ (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg d) hJ) (sq_nonneg _)
  unfold vectorTransitionRate
  refine lt_min zero_lt_one (add_pos_of_pos_of_nonneg (one_div_pos.mpr (Nat.cast_pos.mpr hn)) ?_)
  split_ifs
  · exact ht
  · exact le_min ht (by positivity)

private theorem vectorActualRiskRatio (d n : ℕ) (hn : 0 < n) (ε : ℝ)
    {δ c C b : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hb : 0 < b) (R Rmean : ℝ≥0∞)
    (hRlo : ENNReal.ofReal (c * b * vectorTransitionRate d n ε δ) ≤ R)
    (hRhi : R ≤ ENNReal.ofReal (C * b * vectorTransitionRate d n ε δ))
    (hMlo : ENNReal.ofReal (c * b * vectorEmpiricalMeanSharpRate d n ε δ) ≤ Rmean)
    (hMhi : Rmean ≤ ENNReal.ofReal (C * b * vectorEmpiricalMeanSharpRate d n ε δ))
    (hinclude : R ≤ Rmean) :
    let g := vectorEmpiricalMeanLossFactor d n ε δ
    c / (2 * C) * g ≤ Rmean.toReal / R.toReal ∧
      Rmean.toReal / R.toReal ≤ C / c * g := by
  let a := vectorTransitionRate d n ε δ
  let p := vectorEmpiricalMeanSharpRate d n ε δ
  have ha : 0 < a := vectorTransitionRate_pos d n hn ε δ hδ
  have hp : 0 < p := (one_div_pos.mpr (Nat.cast_pos.mpr hn)).trans_le (le_max_left _ _)
  have hRfin : R ≠ ⊤ := ne_of_lt (hRhi.trans_lt ENNReal.ofReal_lt_top)
  have hMfin : Rmean ≠ ⊤ := ne_of_lt (hMhi.trans_lt ENNReal.ofReal_lt_top)
  have hRlo' : c * a ≤ R.toReal / b := by
    have h := ENNReal.toReal_mono hRfin hRlo
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * b * a)] at h
    apply (le_div_iff₀ hb).mpr
    linarith only [h, show c * a * b = c * b * a by ring]
  have hRhi' : R.toReal / b ≤ C * a := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRhi
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C * b * a)] at h
    apply (div_le_iff₀ hb).mpr
    linarith only [h, show C * a * b = C * b * a by ring]
  have hMlo' : c * p ≤ Rmean.toReal / b := by
    have h := ENNReal.toReal_mono hMfin hMlo
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * b * p)] at h
    apply (le_div_iff₀ hb).mpr
    linarith only [h, show c * p * b = c * b * p by ring]
  have hMhi' : Rmean.toReal / b ≤ C * p := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMhi
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C * b * p)] at h
    apply (div_le_iff₀ hb).mpr
    linarith only [h, show C * p * b = C * b * p by ring]
  have hRpos : 0 < R.toReal := by
    have h : 0 < R.toReal / b := (mul_pos hc ha).trans_le hRlo'
    exact (div_pos_iff_of_pos_right hb).mp h
  have he : (Rmean.toReal / b) / (R.toReal / b) = Rmean.toReal / R.toReal := by
    field_simp [hb.ne', hRpos.ne']
  have h := vectorEmpiricalMeanSharpRisk_ratio_of_matching_rates d n hn ε hδ hδ1 hc hC
    hRlo' hRhi' hMlo' hMhi'
    (div_le_div_of_nonneg_right (ENNReal.toReal_mono hMfin hinclude) hb.le)
  simpa only [he] using h

/-- When both privacy budgets are zero, the three actual ratios equal one. -/
theorem vectorEmpiricalMeanMinimaxRisk_ratio_zero (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΛ : vectorMeanPrivacyScale n ε δ = 0) :
    let Rs := vectorSignMinimaxRisk d n ε δ
    let Rc := vectorCubeMinimaxRisk d n ε δ
    let Rb := vectorBallMinimaxRisk d n ε δ
    let Ms := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
    let Mc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ
    let Mb := vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ
    Ms.toReal / Rs.toReal = 1 ∧ Mc.toReal / Rc.toReal = 1 ∧ Mb.toReal / Rb.toReal = 1 := by
  have he := vectorEmpiricalMeanMinimaxRisk_eq_unrestricted_zero d n hd hn hε hδ hΛ
  have h0 := vectorMinimaxRisk_zero_scale d n hd hn hε hδ hΛ
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  dsimp only
  rw [he.1, he.2.1, he.2.2, h0.1, h0.2.1, h0.2.2]
  simp [hd']

set_option maxHeartbeats 650000 in
/-- Uniform unrestricted transition lower bounds imply the actual risk ratios
on the sign cube, bounded cube and unit ball, with the same constants for
all three domains and all budgets. -/
theorem vectorEmpiricalMeanMinimaxRisk_ratio_of_transition_lower {cAll : ℝ} (hcAll : 0 < cAll)
    (hAll : ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let a := vectorTransitionRate d n ε δ
      ENNReal.ofReal (cAll * d * a) ≤ vectorSignMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (cAll * d * a) ≤ vectorCubeMinimaxRisk d n ε δ ∧
        ENNReal.ofReal (cAll * a) ≤ vectorBallMinimaxRisk d n ε δ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ), 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 →
        let g := vectorEmpiricalMeanLossFactor d n ε δ
        let Rs := vectorSignMinimaxRisk d n ε δ
        let Rc := vectorCubeMinimaxRisk d n ε δ
        let Rb := vectorBallMinimaxRisk d n ε δ
        let Ms := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
        let Mc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ
        let Mb := vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ
        (c * g ≤ Ms.toReal / Rs.toReal ∧ Ms.toReal / Rs.toReal ≤ C * g) ∧
        (c * g ≤ Mc.toReal / Rc.toReal ∧ Mc.toReal / Rc.toReal ≤ C * g) ∧
        (c * g ≤ Mb.toReal / Rb.toReal ∧ Mb.toReal / Rb.toReal ≤ C * g) := by
  obtain ⟨cMean, hcMean, hMean⟩ := vectorEmpiricalMeanMinimaxRisk_sharpRate
  let c := min 1 (min cAll cMean)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hcAll hcMean)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcA : c ≤ cAll := (min_le_right _ _).trans (min_le_left _ _)
  have hcM : c ≤ cMean := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c / (2 * 6144), by positivity, 6144 / c, by positivity, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1
  dsimp only
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hε' : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hL : 0 ≤ vectorMeanPrivacyScale n ε δ := mul_nonneg hn'.le (add_nonneg hε' hδ)
  rcases hL.eq_or_lt with hz | hp
  · have hzero := vectorEmpiricalMeanMinimaxRisk_ratio_zero d n hd hn hε hδ hz.symm
    dsimp only at hzero
    have hs : Real.exp ε - 1 + δ = 0 :=
      (mul_eq_zero.mp hz.symm).resolve_left hn'.ne'
    have hδ0 : δ = 0 := by linarith
    have hg : vectorEmpiricalMeanLossFactor d n ε 0 = 1 := by simp [vectorEmpiricalMeanLossFactor]
    rw [hzero.1, hzero.2.1, hzero.2.2, hδ0, hg]
    simp only [mul_one]
    have hlo : c / (2 * 6144) ≤ 1 := (div_le_one₀ (by norm_num)).mpr (hc1.trans (by norm_num))
    have hhi : 1 ≤ 6144 / c := (one_le_div hc).mpr (hc1.trans (by norm_num))
    exact ⟨⟨hlo,hhi⟩,⟨hlo,hhi⟩,⟨hlo,hhi⟩⟩
  · let a := vectorTransitionRate d n ε δ
    let p := vectorEmpiricalMeanSharpRate d n ε δ
    have ha := (vectorTransitionRate_pos d n hn ε δ hδ).le
    have hp' : 0 ≤ p := (one_div_pos.mpr hn').le.trans (le_max_left _ _)
    have hAlo := hAll d n hd hn ε δ hε hε1 hδ hδ1 hp
    have hAhi := vectorMinimaxRisk_transition_upper d n hd hn hε hε1 hδ hδ1.le hp
    have hM := hMean d n hd hn ε δ hε hε1 hδ hδ1 hp
    dsimp only at hAlo hM
    have compare (b : ℝ) (hb : 0 < b) (R Rmean : ℝ≥0∞)
        (hRlo : ENNReal.ofReal (cAll * b * a) ≤ R)
        (hRhi : R ≤ ENNReal.ofReal (2048 * b * a))
        (hMlo : ENNReal.ofReal (cMean * b * p) ≤ Rmean)
        (hMhi : Rmean ≤ ENNReal.ofReal (6144 * b * p)) (hInclude : R ≤ Rmean) :
        c / (2 * 6144) * vectorEmpiricalMeanLossFactor d n ε δ ≤ Rmean.toReal / R.toReal ∧
          Rmean.toReal / R.toReal ≤ 6144 / c * vectorEmpiricalMeanLossFactor d n ε δ := by
      have hscale (x y z : ℝ) (hxy : x ≤ y) (hz : 0 ≤ z) :
          ENNReal.ofReal (x * b * z) ≤ ENNReal.ofReal (y * b * z) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hxy hb.le) hz)
      exact vectorActualRiskRatio d n hn ε hδ hδ1.le hc (by norm_num) hb R Rmean
        ((hscale c cAll a hcA ha).trans hRlo)
        (hRhi.trans (hscale 2048 6144 a (by norm_num) ha))
        ((hscale c cMean p hcM hp').trans hMlo) hMhi hInclude
    exact ⟨compare d hd' _ _ hAlo.1 hAhi.1 hM.1.1 hM.1.2
      (vectorMeanMinimaxRisk_le_empiricalMean vectorSignRecordValue n ε δ),
      compare d hd' _ _ hAlo.2.1 hAhi.2.1 hM.2.1.1 hM.2.1.2
        (vectorMeanMinimaxRisk_le_empiricalMean (fun x : VectorCubeRecord d => x.val) n ε δ),
      compare 1 zero_lt_one _ _ (by simpa using hAlo.2.2) (by simpa using hAhi.2.2)
        (by simpa using hM.2.2.1) (by simpa using hM.2.2.2)
        (vectorMeanMinimaxRisk_le_empiricalMean (fun x : VectorBallRecord d => x.val) n ε δ)⟩

/-- Along any index set, the actual risk ratio is bounded exactly when the
smaller of the two budget terms is bounded. Division by zero
implements the stated convention at zero effective budget. -/
theorem vectorEmpiricalMeanLossFactor_bddAbove_iff {I : Type*}
    (d n : I → ℕ) (ε δ R : I → ℝ) (hδ : ∀ i, δ i ≤ 1) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C)
    (hR : ∀ i, c * vectorEmpiricalMeanLossFactor (d i) (n i) (ε i) (δ i) ≤ R i ∧
      R i ≤ C * vectorEmpiricalMeanLossFactor (d i) (n i) (ε i) (δ i)) :
    BddAbove (range R) ↔ BddAbove (range fun i =>
      min ((1 - δ i) * ((n i : ℝ) * δ i))
        ((1 - δ i) * ((d i : ℝ) * ((n i : ℝ) * δ i) * vectorMeanPrivacyLog (d i) (ε i) (δ i) /
          vectorMeanPrivacyScale (n i) (ε i) (δ i) ^ 2))) := by
  let b (i : I) := min ((1 - δ i) * ((n i : ℝ) * δ i))
    ((1 - δ i) * ((d i : ℝ) * ((n i : ℝ) * δ i) * vectorMeanPrivacyLog (d i) (ε i) (δ i) /
      vectorMeanPrivacyScale (n i) (ε i) (δ i) ^ 2))
  have he (i : I) : vectorEmpiricalMeanLossFactor (d i) (n i) (ε i) (δ i) = max 1 (b i) := by
    unfold vectorEmpiricalMeanLossFactor b
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (hδ i))]
  change BddAbove (range R) ↔ BddAbove (range b)
  rw [bddAbove_def, bddAbove_def]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K / c, ?_⟩
    rintro _ ⟨i,rfl⟩
    apply (le_div_iff₀ hc).mpr
    calc
      b i * c ≤ c * vectorEmpiricalMeanLossFactor (d i) (n i) (ε i) (δ i) := by
        rw [he, mul_comm (b i) c]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
      _ ≤ R i := (hR i).1
      _ ≤ K := hK _ (mem_range_self i)
  · rintro ⟨K,hK⟩
    refine ⟨C * max 1 K, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hR i).2.trans (mul_le_mul_of_nonneg_left
      (by rw [he]; exact max_le_max_left _ (hK _ (mem_range_self i))) hC)


/-- The actual unrestricted and empirical-mean-only risks satisfy the
same uniform ratio bound on each record domain. -/
theorem vectorEmpiricalMeanMinimaxRisk_ratio :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (ε δ : ℝ), 0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 →
        let g := vectorEmpiricalMeanLossFactor d n ε δ
        let Rs := vectorSignMinimaxRisk d n ε δ
        let Rc := vectorCubeMinimaxRisk d n ε δ
        let Rb := vectorBallMinimaxRisk d n ε δ
        let Ms := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ
        let Mc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ
        let Mb := vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ
        (c * g ≤ Ms.toReal / Rs.toReal ∧ Ms.toReal / Rs.toReal ≤ C * g) ∧
        (c * g ≤ Mc.toReal / Rc.toReal ∧ Mc.toReal / Rc.toReal ≤ C * g) ∧
        (c * g ≤ Mb.toReal / Rb.toReal ∧ Mb.toReal / Rb.toReal ≤ C * g) := by
  obtain ⟨c,hc,h⟩ := vectorMinimaxRisk_transition_lower
  exact vectorEmpiricalMeanMinimaxRisk_ratio_of_transition_lower hc h

/-- On each of the three domains, the empirical-mean-only procedure class
is rate-optimal along a family exactly when the minimum of the two
scaled budget terms is bounded. -/
theorem vectorEmpiricalMeanMinimaxRisk_ratio_bddAbove_iff {I : Type*}
    (d n : I → ℕ) (ε δ : I → ℝ)
    (hd : ∀ i, 0 < d i) (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i)
    (hε₁ : ∀ i, ε i ≤ 1) (hδ : ∀ i, 0 ≤ δ i) (hδ₁ : ∀ i, δ i < 1) :
    let b (i : I) := min ((1 - δ i) * ((n i : ℝ) * δ i))
      ((1 - δ i) * ((d i : ℝ) * ((n i : ℝ) * δ i) * vectorMeanPrivacyLog (d i) (ε i) (δ i) /
        vectorMeanPrivacyScale (n i) (ε i) (δ i) ^ 2))
    let Rs (i : I) := (vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d i)) (n i) (ε i) (δ i)).toReal /
      (vectorSignMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    let Rc (i : I) :=
      (vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord (d i) => x.val) (n i) (ε i) (δ i)).toReal /
        (vectorCubeMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    let Rb (i : I) :=
      (vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord (d i) => x.val) (n i) (ε i) (δ i)).toReal /
        (vectorBallMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    (BddAbove (range Rs) ↔ BddAbove (range b)) ∧
      (BddAbove (range Rc) ↔ BddAbove (range b)) ∧
      (BddAbove (range Rb) ↔ BddAbove (range b)) := by
  obtain ⟨c,hc,C,hC,h⟩ := vectorEmpiricalMeanMinimaxRisk_ratio
  dsimp only
  have hi (i : I) := h (d i) (n i) (hd i) (hn i) (ε i) (δ i) (hε i) (hε₁ i) (hδ i) (hδ₁ i)
  have hb R := vectorEmpiricalMeanLossFactor_bddAbove_iff d n ε δ R (fun i => (hδ₁ i).le) hc hC.le
  exact ⟨hb _ (fun i => (hi i).1), hb _ (fun i => (hi i).2.1), hb _ (fun i => (hi i).2.2)⟩

private theorem riskRatio_tendsto_atTop_iff {I : Type*} (l : Filter I)
    (a b δ R : I → ℝ) {c C δbar : ℝ} (hc : 0 < c) (hC : 0 < C) (hbar : δbar < 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hδ : ∀ i, 0 ≤ δ i)
    (hδbar : ∀ i, δ i ≤ δbar)
    (hR : ∀ i, c * max 1 ((1 - δ i) * min (a i) (b i)) ≤ R i ∧
      R i ≤ C * max 1 ((1 - δ i) * min (a i) (b i))) :
    Tendsto R l atTop ↔ Tendsto a l atTop ∧ Tendsto b l atTop := by
  have hupper (i : I) : R i ≤ C * max 1 (min (a i) (b i)) :=
    (hR i).2.trans (mul_le_mul_of_nonneg_left (max_le_max_left _
      (mul_le_of_le_one_left (le_min (ha i) (hb i)) (by linarith [hδ i]))) hC.le)
  constructor
  · intro h
    have hmin : Tendsto (fun i => min (a i) (b i)) l atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [tendsto_atTop.1 h (C * max 2 x)] with i hi
      have hmax := le_of_mul_le_mul_left (hi.trans (hupper i)) hC
      rcases le_max_iff.mp hmax with hsmall | hlarge
      · linarith [le_max_left (2 : ℝ) x]
      · exact (le_max_right _ _).trans hlarge
    exact ⟨tendsto_atTop_mono (fun _ => min_le_left _ _) hmin,
      tendsto_atTop_mono (fun _ => min_le_right _ _) hmin⟩
  · rintro ⟨haTop,hbTop⟩
    have hmin : Tendsto (fun i => min (a i) (b i)) l atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [tendsto_atTop.1 haTop x, tendsto_atTop.1 hbTop x] with _ h₁ h₂
      exact le_min h₁ h₂
    apply tendsto_atTop_mono _ ((tendsto_const_mul_atTop_of_pos
      (mul_pos hc (sub_pos.mpr hbar))).mpr hmin)
    intro i
    calc
      c * (1 - δbar) * min (a i) (b i) ≤ c * ((1 - δ i) * min (a i) (b i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sub_le_sub_left (hδbar i) 1)
            (le_min (ha i) (hb i))) hc.le
      _ ≤ c * max 1 ((1 - δ i) * min (a i) (b i)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
      _ ≤ R i := (hR i).1

/-- For allowances bounded away from one, the three actual risk ratios
diverge exactly when both budget terms diverge. -/
theorem vectorEmpiricalMeanMinimaxRisk_ratio_tendsto_atTop_iff {I : Type*}
    (l : Filter I) (d n : I → ℕ) (ε δ : I → ℝ)
    (hd : ∀ i, 0 < d i) (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i)
    (hε₁ : ∀ i, ε i ≤ 1) (hδ : ∀ i, 0 ≤ δ i)
    {δbar : ℝ} (hδbar : ∀ i, δ i ≤ δbar) (hbar : δbar < 1) :
    let a (i : I) := (n i : ℝ) * δ i
    let b (i : I) := (d i : ℝ) * a i * vectorMeanPrivacyLog (d i) (ε i) (δ i) /
      vectorMeanPrivacyScale (n i) (ε i) (δ i) ^ 2
    let Rs (i : I) := (vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d i)) (n i) (ε i) (δ i)).toReal /
      (vectorSignMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    let Rc (i : I) :=
      (vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord (d i) => x.val) (n i) (ε i) (δ i)).toReal /
        (vectorCubeMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    let Rb (i : I) :=
      (vectorEmpiricalMeanMinimaxRisk (fun x : VectorBallRecord (d i) => x.val) (n i) (ε i) (δ i)).toReal /
        (vectorBallMinimaxRisk (d i) (n i) (ε i) (δ i)).toReal
    (Tendsto Rs l atTop ↔ Tendsto a l atTop ∧ Tendsto b l atTop) ∧
      (Tendsto Rc l atTop ↔ Tendsto a l atTop ∧ Tendsto b l atTop) ∧
      (Tendsto Rb l atTop ↔ Tendsto a l atTop ∧ Tendsto b l atTop) := by
  obtain ⟨c,hc,C,hC,h⟩ := vectorEmpiricalMeanMinimaxRisk_ratio
  dsimp only
  have ha (i : I) : 0 ≤ (n i : ℝ) * δ i := mul_nonneg (Nat.cast_nonneg _) (hδ i)
  have hb (i : I) : 0 ≤ (d i : ℝ) * ((n i : ℝ) * δ i) *
      vectorMeanPrivacyLog (d i) (ε i) (δ i) / vectorMeanPrivacyScale (n i) (ε i) (δ i)^2 := by
    have hj : 0 ≤ vectorMeanPrivacyLog (d i) (ε i) (δ i) := by
      unfold vectorMeanPrivacyLog
      split_ifs
      · positivity
      · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha i)) hj) (sq_nonneg _)
  have hi (i : I) := h (d i) (n i) (hd i) (hn i) (ε i) (δ i) (hε i) (hε₁ i) (hδ i)
    ((hδbar i).trans_lt hbar)
  have hiff R := riskRatio_tendsto_atTop_iff l _ _ δ R hc hC hbar ha hb hδ hδbar
  exact ⟨hiff _ (fun i => (hi i).1), hiff _ (fun i => (hi i).2.1), hiff _ (fun i => (hi i).2.2)⟩

set_option maxHeartbeats 800000 in
/-- Along the transition sequence, the two empirical-mean-only
cube risks are both of order N^(2/3) log N. -/
theorem vectorEmpiricalMeanMinimaxRisk_transitionSequence :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1/3) : ℝ) →
      δ = (n : ℝ) ^ (-(2/3) : ℝ) / Real.sqrt (Real.log n) →
      let b := (n : ℝ) ^ (2/3 : ℝ) * Real.log n
      let Rs := vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := n)) n ε δ
      let Rc := vectorEmpiricalMeanMinimaxRisk (fun x : VectorCubeRecord n => x.val) n ε δ
      (ENNReal.ofReal (c*b) ≤ Rs ∧ Rs ≤ ENNReal.ofReal (6144*b)) ∧
      (ENNReal.ofReal (c*b) ≤ Rc ∧ Rc ≤ ENNReal.ofReal (6144*b)) := by
  obtain ⟨c,hc,hrate⟩ := vectorEmpiricalMeanMinimaxRisk_sharpRate
  refine ⟨c/24,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [vectorTwoLevelScore_transitionSequence_calibration 1 1,
    tendsto_atTop.1 hlog 36] with n hn hl₃₆ ε δ ha hδ
  obtain ⟨hn,hcal⟩ := hn
  obtain ⟨hε,hε₁,hδ₀,hδa,_,_,_,_,_⟩ := hcal ha hδ
  dsimp only
  let x : ℝ := n
  let u := x ^ (1/3 : ℝ)
  let A := x * (Real.exp ε - 1)
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog n ε δ
  let l := Real.log x
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hx₁ : 1 ≤ x := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have hl₁ : 1 ≤ l := by change 36 ≤ l at hl₃₆; linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hlu : l ≤ u := by
    unfold u
    rw [Real.rpow_def_of_pos hx]
    have h := Real.quadratic_le_exp_of_nonneg (x := l*(1/3)) (by positivity)
    change 1+l*(1/3)+(l*(1/3))^2/2 ≤ Real.exp (l*(1/3)) at h
    nlinarith [mul_nonneg (show 0 ≤ l-36 by exact sub_nonneg.mpr hl₃₆)
      (show 0 ≤ l by linarith)]
  have hux : u ≤ x := by
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (show (1/3 : ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one x)
  have hA : A = x ^ (2/3 : ℝ) := by
    unfold A
    nth_rw 1 [← Real.rpow_one x]
    rw [ha, ← Real.rpow_add hx]
    norm_num
  have hA₂ : A^2 = x*u := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    change x ^ (2/3*(↑(2:ℕ) : ℝ)) = x * x ^ (1/3 : ℝ)
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  have hAu : x/u = A := by
    rw [hA]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_sub hx]
    norm_num
  have hA₀ : 0 < A := mul_pos hx (hδ₀.trans hδa)
  have hLmin : A ≤ L := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ₀.le) hx.le
  have hLmax : L ≤ 2*A := by
    change x * (Real.exp ε - 1 + δ) ≤ 2 * (x * (Real.exp ε - 1))
    nlinarith [mul_le_mul_of_nonneg_left hδa.le hx.le]
  have hL₀ : 0 < L := hA₀.trans_le hLmin
  have hδhalf : δ ≤ 1/2 := by
    apply hδa.le.trans
    rw [ha, Real.rpow_neg hx.le]
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hj : l/3 ≤ J ∧ J ≤ l := by
    have hroot : 0 < Real.sqrt l := Real.sqrt_pos.2 (by linarith)
    have hlog : Real.log ((Real.exp ε - 1) / δ) = l/3 + Real.log (Real.sqrt l) := by
      rw [ha, hδ, Real.log_div (Real.rpow_pos_of_pos hx _).ne'
        (div_pos (Real.rpow_pos_of_pos hx _) hroot).ne',
        Real.log_div (Real.rpow_pos_of_pos hx _).ne' hroot.ne',
        Real.log_rpow hx, Real.log_rpow hx]
      ring
    have hlognon : 0 ≤ Real.log (Real.sqrt l) :=
      Real.log_nonneg (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hl₁)
    have hlogupper : Real.log (Real.sqrt l) ≤ (l-1)/2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith : 0 < l)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < l by linarith)]
    unfold J vectorMeanPrivacyLog relativeGaussianLog
    rw [ite_eq_right hδ₀.ne', hlog, max_eq_right (by linarith)]
    change l/3 ≤ min x (1+(l/3+Real.log (Real.sqrt l))) ∧
      min x (1+(l/3+Real.log (Real.sqrt l))) ≤ l
    exact ⟨le_min (by linarith [hlu.trans hux]) (by linarith),
      (min_le_right _ _).trans (by linarith)⟩
  let t := x*J/L^2
  have hlow : l/u/12 ≤ t := by
    change l/u/12 ≤ x*J/L^2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj.1 hx.le)
      (sq_nonneg L)).trans' ?_
    calc
      l/u/12 = (x*(l/3))/(2*A)^2 := by
        have hh : (2*A)^2 = 4*x*u := by nlinarith [hA₂]
        rw [hh]
        field_simp
        ring
      _ ≤ (x*(l/3))/L^2 := by
        apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL₀)
        gcongr
  have hupp : t ≤ l/u := by
    calc
      t ≤ (x*l)/A^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA₀) (by gcongr) |>.trans'
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj.2 hx.le) (sq_nonneg L))
      _ = l/u := by rw [hA₂]; field_simp
  have hcap : t ≤ 1 := hupp.trans ((div_le_one₀ hu).2 hlu)
  have haHi : 1/x ≤ l/u := by
    exact (div_le_div_of_nonneg_left zero_le_one hu hux).trans
      (div_le_div_of_nonneg_right hl₁ hu.le)
  have hs : l/u/24 ≤ vectorEmpiricalMeanSharpRate n n ε δ ∧
      vectorEmpiricalMeanSharpRate n n ε δ ≤ l/u := by
    unfold vectorEmpiricalMeanSharpRate
    change l/u/24 ≤ max (1/x) ((1-δ)*min 1 t) ∧ max (1/x) ((1-δ)*min 1 t) ≤ l/u
    rw [min_eq_right hcap]
    have ht₀ : 0 ≤ t := (by positivity : 0 ≤ l/u/12).trans hlow
    have hδhalf' : (1:ℝ)/2 ≤ 1-δ := by linarith
    refine ⟨?_,max_le haHi ((mul_le_of_le_one_left ht₀ (by linarith [hδ₀])).trans hupp)⟩
    calc
      l/u/24 = (1/2)*(l/u/12) := by ring
      _ ≤ (1-δ)*t := mul_le_mul hδhalf' hlow (by positivity) (by linarith)
      _ ≤ max (1/x) ((1-δ)*t) := le_max_right _ _
  have hbase : x*(l/u) = x^(2/3 : ℝ)*l := by
    rw [← hA, ← hAu]
    ring
  obtain ⟨⟨hsl,hsu⟩,⟨hcl,hcu⟩,_⟩ := hrate n n hn hn ε δ hε.le hε₁ hδ₀.le
    (hδhalf.trans_lt (by norm_num)) hL₀
  have hlower : ENNReal.ofReal (c/24*(x^(2/3 : ℝ)*l)) ≤
      ENNReal.ofReal (c*x*vectorEmpiricalMeanSharpRate n n ε δ) := by
    apply ENNReal.ofReal_le_ofReal
    rw [← hbase, show c/24*(x*(l/u)) = c*x*(l/u/24) by ring]
    exact mul_le_mul_of_nonneg_left hs.1 (by positivity)
  have hupper : ENNReal.ofReal (6144*x*vectorEmpiricalMeanSharpRate n n ε δ) ≤
      ENNReal.ofReal (6144*(x^(2/3 : ℝ)*l)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [← hbase, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  exact ⟨⟨hlower.trans hsl,hsu.trans hupper⟩,⟨hlower.trans hcl,hcu.trans hupper⟩⟩

end FormalDP
