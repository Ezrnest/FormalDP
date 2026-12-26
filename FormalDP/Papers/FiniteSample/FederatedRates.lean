import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Sitewise Fisher and transport profiles and their threshold algebra. -/

noncomputable section
open scoped ENNReal

namespace FormalDP

variable {ι : Type*} [Fintype ι]

/-- The separate multiplicative contribution to the single-site comparison. -/
def federatedMultiplicativeWeight (n : ℕ) (ε : ℝ) : ℝ :=
  n * min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2)

/-- The quadratic contribution to the additive single-site comparison. -/
def federatedFisherWeight (n : ℕ) (δ : ℝ) : ℝ :=
  n * min 1 (δ * Real.sqrt n)

/-- The linear contribution to the additive single-site comparison. -/
def federatedTransportWeight (n : ℕ) (δ : ℝ) : ℝ := n * δ

/-- The additive comparison takes the smaller term at each site before summing. -/
def federatedRateProfile (b w a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (b i * t ^ 2 + min (w i * t ^ 2) (a i * t))

/-- Both the common-mean and affine prevalence profiles use the same site weights.
The slope is `1` for common means; nonnegative prevalence slopes incorporate relabeling. -/
def federatedPrivacyProfile (n : ι → ℕ) (ε δ s : ι → ℝ) (t : ℝ) : ℝ :=
  federatedRateProfile (fun i => s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i))
    (fun i => s i ^ 2 * federatedFisherWeight (n i) (δ i))
    (fun i => s i * federatedTransportWeight (n i) (δ i)) t

@[simp] theorem federatedRateProfile_zero (b w a : ι → ℝ) :
    federatedRateProfile b w a 0 = 0 := by simp [federatedRateProfile]

theorem continuous_federatedRateProfile (b w a : ι → ℝ) :
    Continuous (federatedRateProfile b w a) := by
  unfold federatedRateProfile
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_const.mul (continuous_id.pow 2)).add
      ((continuous_const.mul (continuous_id.pow 2)).min (continuous_const.mul continuous_id)))

theorem federatedRateProfile_nonneg (b w a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ federatedRateProfile b w a t := by
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (mul_nonneg (hb i) (sq_nonneg _))
    (le_min (mul_nonneg (hw i) (sq_nonneg _)) (mul_nonneg (ha i) ht))

theorem federatedRateProfile_scale_le (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) {rate t : ℝ} (hrate : 0 ≤ rate) (hrate1 : rate ≤ 1) :
    federatedRateProfile b w a (rate * t) ≤ rate * federatedRateProfile b w a t := by
  have hsq : rate ^ 2 ≤ rate := by nlinarith [mul_nonneg hrate (sub_nonneg.mpr hrate1)]
  have hquad (c : ℝ) (hc : 0 ≤ c) : c * (rate * t) ^ 2 ≤ rate * (c * t ^ 2) := by
    calc
      _ = rate ^ 2 * (c * t ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (mul_nonneg hc (sq_nonneg _))
  unfold federatedRateProfile
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add, mul_min_of_nonneg _ _ hrate]
  exact add_le_add (hquad (b i) (hb i))
    (min_le_min (hquad (w i) (hw i)) (by ring_nf; exact le_rfl))

theorem federatedRateProfile_le_scale (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) {rate t : ℝ} (hrate : 1 ≤ rate) :
    rate * federatedRateProfile b w a t ≤ federatedRateProfile b w a (rate * t) := by
  have hpos : 0 < rate := zero_lt_one.trans_le hrate
  have hbound := federatedRateProfile_scale_le b w a hb hw
    (t := rate * t) (rate := rate⁻¹) (inv_nonneg.mpr hpos.le) ((inv_le_one₀ hpos).2 hrate)
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hbound
  have h := mul_le_mul_of_nonneg_left hbound hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h

/-- The first distance at which the profile reaches one, with infinity for an
empty crossing set. All finite distances under consideration are nonnegative. -/
def federatedRateThreshold (b w a : ι → ℝ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b w a t}, ENNReal.ofReal t.val

theorem federatedRateThreshold_eq_of_root (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r)
    (heq : federatedRateProfile b w a r = 1) :
    federatedRateThreshold b w a = ENNReal.ofReal r := by
  unfold federatedRateThreshold
  apply le_antisymm
  · exact iInf_le (fun t : {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b w a t} =>
      ENNReal.ofReal t.val) ⟨r, hr.le, heq.ge⟩
  refine le_iInf fun t => ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
  have hrate : t.val / r < 1 := (div_lt_one₀ hr).2 hlt
  have hbound := federatedRateProfile_scale_le b w a hb hw (t := r)
    (div_nonneg t.property.1 hr.le) hrate.le
  rw [div_mul_cancel₀ _ hr.ne', heq, mul_one] at hbound
  exact (not_le_of_gt hrate) (t.property.2.trans hbound)

theorem exists_federatedRateProfile_root (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (h1 : 0 < federatedRateProfile b w a 1) :
    ∃ r : ℝ, 0 < r ∧ federatedRateProfile b w a r = 1 := by
  let L := 1 + (federatedRateProfile b w a 1)⁻¹
  have hL : 1 ≤ L := le_add_of_nonneg_right (inv_nonneg.mpr h1.le)
  have hcross : 1 ≤ federatedRateProfile b w a L := by
    have hle := federatedRateProfile_le_scale b w a hb hw (t := 1) hL
    rw [mul_one] at hle
    apply le_trans _ hle
    dsimp [L]
    rw [add_mul, one_mul, inv_mul_cancel₀ h1.ne']
    linarith
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc (zero_le_one.trans hL)
    (continuous_federatedRateProfile b w a).continuousOn
    (show 1 ∈ Set.Icc (federatedRateProfile b w a 0) (federatedRateProfile b w a L) by simp [hcross])
  refine ⟨r, lt_of_le_of_ne hr.1 (fun he => ?_), h⟩
  rw [← he, federatedRateProfile_zero] at h
  exact zero_ne_one h

/-- Each positive profile has a unique positive threshold. -/
theorem federatedRateProfile_root_unique (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hroot : federatedRateProfile b w a r = 1) (hroot' : federatedRateProfile b w a t = 1) :
    r = t := by
  have he := (federatedRateThreshold_eq_of_root b w a hb hw hr hroot).symm.trans
    (federatedRateThreshold_eq_of_root b w a hb hw ht hroot')
  exact (ENNReal.ofReal_eq_ofReal_iff hr.le ht.le).mp he

/-- A zero threshold profile represents an uninformative experiment. -/
theorem federatedRateThreshold_eq_top_of_zero (b w a : ι → ℝ)
    (h : ∀ t ≥ 0, federatedRateProfile b w a t = 0) :
    federatedRateThreshold b w a = ⊤ := by
  unfold federatedRateThreshold
  apply top_unique
  refine le_iInf fun t => ?_
  have ht := t.property.2
  rw [h _ t.property.1] at ht
  exact (by norm_num at ht)

/-- The quadratic branch has threshold the reciprocal of the square root
of its total weight, including infinity at zero total weight. -/
theorem federatedRateThreshold_quadratic (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    federatedRateThreshold b 0 0 =
    if (∑ i, b i) = 0 then ⊤ else ENNReal.ofReal (Real.sqrt (∑ i, b i))⁻¹ := by
  have hq (t : ℝ) : federatedRateProfile b 0 0 t = (∑ i, b i) * t ^ 2 := by
    simp [federatedRateProfile, Finset.sum_mul]
  by_cases h : (∑ i, b i) = 0
  · rw [ite_eq_left h]
    exact federatedRateThreshold_eq_top_of_zero b 0 0 (fun t _ => by simp [hq, h])
  have hpos : 0 < ∑ i, b i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hb i) (Ne.symm h)
  have hs : 0 < Real.sqrt (∑ i, b i) := Real.sqrt_pos.2 hpos
  rw [ite_eq_right h]
  apply federatedRateThreshold_eq_of_root b 0 0 hb (fun _ => le_rfl) (inv_pos.2 hs)
  rw [hq, inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ h]

/-- Enlarging a nonnegative-distance comparison profile can only move its threshold left. -/
theorem federatedRateThreshold_antitone (b w a b' w' a' : ι → ℝ)
    (h : ∀ t ≥ 0, federatedRateProfile b w a t ≤ federatedRateProfile b' w' a' t) :
    federatedRateThreshold b' w' a' ≤ federatedRateThreshold b w a := by
  unfold federatedRateThreshold
  refine le_iInf fun t => ?_
  let u : {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b' w' a' t} :=
    ⟨t.val, t.property.1, t.property.2.trans (h _ t.property.1)⟩
  exact iInf_le _ u

theorem federatedRateProfile_decomposition (b w a : ι → ℝ) (t : ℝ) :
    federatedRateProfile b w a t =
      federatedRateProfile b 0 0 t + federatedRateProfile 0 w a t := by
  simp [federatedRateProfile, Finset.sum_add_distrib]

/-- The combined threshold lies within a factor two of the earlier
single-branch threshold. The inequalities also hold with infinite thresholds. -/
theorem federatedRateThreshold_combined (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    let r := federatedRateThreshold b w a
    let m := min (federatedRateThreshold b 0 0) (federatedRateThreshold 0 w a)
    m ≤ 2 * r ∧ r ≤ m := by
  dsimp
  constructor
  · conv_rhs => rw [federatedRateThreshold]
    rw [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    refine le_iInf fun t => ?_
    have hsum := t.property.2
    rw [federatedRateProfile_decomposition] at hsum
    have hsplit : 1 / 2 ≤ federatedRateProfile b 0 0 t.val ∨
        1 / 2 ≤ federatedRateProfile 0 w a t.val := by
      by_contra! hn
      linarith [hn.1, hn.2]
    have hle (b' w' a' : ι → ℝ) (hb' : ∀ i, 0 ≤ b' i) (hw' : ∀ i, 0 ≤ w' i)
        (hhalf : 1 / 2 ≤ federatedRateProfile b' w' a' t.val) :
        federatedRateThreshold b' w' a' ≤ 2 * ENNReal.ofReal t.val := by
      have hscale := federatedRateProfile_le_scale b' w' a' hb' hw' (t := t.val)
        (show (1 : ℝ) ≤ 2 by norm_num)
      have hroot : 1 ≤ federatedRateProfile b' w' a' (2 * t.val) := by linarith
      have hpos : 0 ≤ 2 * t.val := mul_nonneg (by norm_num) t.property.1
      let u : {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b' w' a' t} :=
        ⟨2 * t.val, hpos, hroot⟩
      calc
        _ ≤ ENNReal.ofReal u.val := iInf_le _ u
        _ = _ := by dsimp [u]; rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rcases hsplit with h | h
    · exact (min_le_left _ _).trans (hle b 0 0 hb (fun _ => le_rfl) h)
    · exact (min_le_right _ _).trans (hle 0 w a (fun _ => le_rfl) hw h)
  · apply le_min
    · apply federatedRateThreshold_antitone
      intro t ht
      rw [federatedRateProfile_decomposition b w a t]
      exact le_add_of_nonneg_right
        (federatedRateProfile_nonneg 0 w a ht (fun _ => le_rfl) hw ha)
    · apply federatedRateThreshold_antitone
      intro t ht
      rw [federatedRateProfile_decomposition b w a t]
      exact le_add_of_nonneg_left
        (federatedRateProfile_nonneg b 0 0 ht hb (fun _ => le_rfl) (fun _ => le_rfl))

section CappedRadius

/-- The interval cutoff with the correct infinite convention when both
branches vanish. -/
def federatedCappedRadius {ι : Type*} [Fintype ι] (b w a : ι → ℝ) (h : ℝ) : ℝ :=
  (min (ENNReal.ofReal h) (federatedRateThreshold b w a)).toReal

private theorem federatedRateProfile_mono_nonneg {ι : Type*} [Fintype ι] (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    federatedRateProfile b w a t ≤ federatedRateProfile b w a u := by
  apply Finset.sum_le_sum
  intro i _
  have hsq := (sq_le_sq₀ ht (ht.trans hu)).2 hu
  exact add_le_add (mul_le_mul_of_nonneg_left hsq (hb i))
    (min_le_min (mul_le_mul_of_nonneg_left hsq (hw i))
      (mul_le_mul_of_nonneg_left hu (ha i)))

private theorem federatedRateThreshold_pos {ι : Type*} [Fintype ι] (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    0 < federatedRateThreshold b w a := by
  let u := federatedRateProfile b w a 1
  have hu : 0 ≤ u := federatedRateProfile_nonneg b w a zero_le_one hb hw ha
  let x := 1 / (2 * (1 + u))
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
  have hlt : federatedRateProfile b w a x < 1 := by
    have hh := federatedRateProfile_scale_le b w a hb hw hx.le hx1 (t := 1)
    rw [mul_one] at hh
    apply hh.trans_lt
    rw [show x * u = u / (2 * (1 + u)) by dsimp [x]; ring]
    exact (div_lt_one₀ (by positivity)).2 (by linarith)
  apply (ENNReal.ofReal_pos.2 hx).trans_le
  unfold federatedRateThreshold
  refine le_iInf fun t => ENNReal.ofReal_le_ofReal ?_
  by_contra! h
  exact (not_le_of_gt ((federatedRateProfile_mono_nonneg b w a hb hw ha t.property.1 h.le).trans_lt hlt))
    t.property.2

/-- The scaled cutoff provides a feasible local testing separation for
every heterogeneous profile, including a zero-information experiment. -/
theorem federatedCappedRadius_scaled {ι : Type*} [Fintype ι] (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    {h ζ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    let x := ζ * federatedCappedRadius b w a h
    0 ≤ x ∧ x ≤ h ∧ x ≤ ζ ∧ federatedRateProfile b w a x ≤ 1 := by
  let T := min (ENNReal.ofReal h) (federatedRateThreshold b w a)
  let H := T.toReal
  let x := ζ * H
  change 0 ≤ x ∧ x ≤ h ∧ x ≤ ζ ∧ _
  have hT : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hT0 : 0 < T := lt_min (ENNReal.ofReal_pos.2 hh)
    (federatedRateThreshold_pos b w a hb hw ha)
  have hH : 0 < H := ENNReal.toReal_pos hT0.ne' hT
  have hHh : H ≤ h := by
    simpa only [ENNReal.toReal_ofReal hh.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _ :
        T ≤ ENNReal.ofReal h)
  have hx : 0 ≤ x := mul_nonneg hζ.le hH.le
  have hxH : x < H := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hζ1 hH
  refine ⟨hx, hxH.le.trans hHh, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hHh.trans hh1) hζ.le
  · by_contra! hcross
    have hlt : ENNReal.ofReal x < federatedRateThreshold b w a := by
      have hlt' := (ENNReal.ofReal_lt_ofReal_iff hH).2 hxH
      rw [show H = T.toReal from rfl, ENNReal.ofReal_toReal hT] at hlt'
      exact hlt'.trans_le (min_le_right _ _)
    exact hlt.not_ge (iInf_le
      (fun t : {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b w a t} => ENNReal.ofReal t.val)
      ⟨x, hx, hcross.le⟩)


end CappedRadius

/-- Cutting all three thresholds at the interval radius preserves their
comparison up to the same factor of two. -/
theorem federatedCappedRadius_combined (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (h : ℝ) :
    let R := federatedCappedRadius b w a h
    let M := min (federatedCappedRadius b 0 0 h) (federatedCappedRadius 0 w a h)
    M ≤ 2 * R ∧ R ≤ M := by
  let H := ENNReal.ofReal h
  let r := federatedRateThreshold b w a
  let p := federatedRateThreshold b 0 0
  let q := federatedRateThreshold 0 w a
  let t := min p q
  have hH : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr : min H r ≠ ⊤ := ne_top_of_le_ne_top hH (min_le_left _ _)
  have ht : min H t ≠ ⊤ := ne_top_of_le_ne_top hH (min_le_left _ _)
  have hp : min H p ≠ ⊤ := ne_top_of_le_ne_top hH (min_le_left _ _)
  have hq : min H q ≠ ⊤ := ne_top_of_le_ne_top hH (min_le_left _ _)
  have hreal : min (min H p).toReal (min H q).toReal = (min H t).toReal := by
    rw [← ENNReal.toReal_min hp hq]
    congr 1
    change min (min H p) (min H q) = min H (min p q)
    simp only [min_assoc, min_left_comm]
    rw [← min_assoc H H, min_self]
  obtain ⟨hleft, hright⟩ := federatedRateThreshold_combined b w a hb hw ha
  change min (min H p).toReal (min H q).toReal ≤ 2 * (min H r).toReal ∧
    (min H r).toReal ≤ min (min H p).toReal (min H q).toReal
  rw [hreal]
  constructor
  · have hle : min H t ≤ 2 * min H r := by
      rw [mul_min]
      apply le_min
      · exact (min_le_left _ _).trans (by simpa only [one_mul] using
          (mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) H))
      · exact (min_le_right _ _).trans hleft
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hr) hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h'
  · exact ENNReal.toReal_mono ht (min_le_min le_rfl hright)

/-- Squaring the capped thresholds is the squared-loss rate, with the two
instrumental branches equivalent up to a universal factor four. -/
theorem federatedCappedRadius_sq_combined (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (h : ℝ) :
    let R := (federatedCappedRadius b w a h)^2
    let M := min ((federatedCappedRadius b 0 0 h)^2) ((federatedCappedRadius 0 w a h)^2)
    M ≤ 4 * R ∧ R ≤ M := by
  obtain ⟨hle, hge⟩ := federatedCappedRadius_combined b w a hb hw ha h
  let Rp := federatedCappedRadius b 0 0 h
  let Ra := federatedCappedRadius 0 w a h
  let R := federatedCappedRadius b w a h
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hRp : 0 ≤ Rp := ENNReal.toReal_nonneg
  have hRa : 0 ≤ Ra := ENNReal.toReal_nonneg
  have he : min (Rp ^ 2) (Ra ^ 2) = (min Rp Ra) ^ 2 := by
    rcases le_total Rp Ra with hl | hr
    · rw [min_eq_left hl, min_eq_left ((sq_le_sq₀ hRp hRa).2 hl)]
    · rw [min_eq_right hr, min_eq_right ((sq_le_sq₀ hRa hRp).2 hr)]
  change min (Rp ^ 2) (Ra ^ 2) ≤ 4 * R ^ 2 ∧ R ^ 2 ≤ min (Rp ^ 2) (Ra ^ 2)
  rw [he]
  have hM : 0 ≤ min Rp Ra := le_min hRp hRa
  refine ⟨?_, (sq_le_sq₀ hR hM).2 hge⟩
  have h := (sq_le_sq₀ hM (mul_nonneg (by norm_num) hR)).2 hle
  nlinarith only [h]

/-- The multiplicative-only square radius is the usual inverse total
information, with the interval-radius convention at zero information. -/
theorem federatedCappedRadius_quadratic_sq (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ℝ) (hh : 0 ≤ h) :
    federatedCappedRadius b 0 0 h ^ 2 =
      if (∑ i, b i) = 0 then h ^ 2 else min (h ^ 2) (∑ i, b i)⁻¹ := by
  unfold federatedCappedRadius
  rw [federatedRateThreshold_quadratic b hb]
  by_cases hz : (∑ i, b i) = 0
  · rw [ite_eq_left hz, ite_eq_left hz, min_eq_left le_top, ENNReal.toReal_ofReal hh]
  have hp : 0 < ∑ i, b i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hb i) (Ne.symm hz)
  have hs : 0 ≤ (Real.sqrt (∑ i, b i))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [ite_eq_right hz, ite_eq_right hz, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min hh hs)]
  rcases le_total h (Real.sqrt (∑ i, b i))⁻¹ with hl | hr
  · have hsq := (sq_le_sq₀ hh hs).2 hl
    rw [inv_pow, Real.sq_sqrt hp.le] at hsq
    rw [min_eq_left hl, min_eq_left hsq]
  · have hsq := (sq_le_sq₀ hs hh).2 hr
    rw [inv_pow, Real.sq_sqrt hp.le] at hsq
    rw [min_eq_right hr, min_eq_right hsq, inv_pow, Real.sq_sqrt hp.le]

/-- A finite threshold is attained at a positive root. -/
theorem exists_federatedRateThreshold_root_of_finite (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (hfin : federatedRateThreshold b w a ≠ ⊤) :
    ∃ r > 0, federatedRateProfile b w a r = 1 ∧
      federatedRateThreshold b w a = ENNReal.ofReal r := by
  let S := {t : ℝ // 0 ≤ t ∧ 1 ≤ federatedRateProfile b w a t}
  rcases isEmpty_or_nonempty S with hempty | hS
  · exact (hfin (iInf_of_empty _)).elim
  obtain ⟨s⟩ := hS
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc s.property.1
    (continuous_federatedRateProfile b w a).continuousOn
    (show 1 ∈ Set.Icc (federatedRateProfile b w a 0) (federatedRateProfile b w a s.val)
      by simpa using s.property.2)
  have hp : 0 < r := lt_of_le_of_ne hr.1 (fun he => by rw [← he, federatedRateProfile_zero] at hroot; norm_num at hroot)
  exact ⟨r, hp, hroot, federatedRateThreshold_eq_of_root b w a hb hw hp hroot⟩

/-- Clipping a known finite threshold gives the smaller squared radius. -/
theorem federatedCappedRadius_sq_of_threshold_eq (b w a : ι → ℝ) {r h : ℝ}
    (hr : 0 ≤ r) (hh : 0 ≤ h) (he : federatedRateThreshold b w a = ENNReal.ofReal r) :
    federatedCappedRadius b w a h ^ 2 = min (h^2) (r^2) := by
  unfold federatedCappedRadius
  rw [he, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min hh hr)]
  rcases le_total h r with h' | h'
  · rw [min_eq_left h', min_eq_left ((sq_le_sq₀ hh hr).2 h')]
  · rw [min_eq_right h', min_eq_right ((sq_le_sq₀ hr hh).2 h')]

end FormalDP
end
