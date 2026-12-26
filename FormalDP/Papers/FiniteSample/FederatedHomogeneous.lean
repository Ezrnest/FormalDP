import FormalDP.Papers.FiniteSample.FederatedRate
import FormalDP.PrivateStatistics.FederatedSiteComparison

/-! Equal-site common-mean rates. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem homogeneousProfile_additive {ι : Type*} [Fintype ι]
    (w a t : ℝ) :
    federatedRateProfile (ι := ι) 0 (fun _ => w) (fun _ => a) t =
      min ((Fintype.card ι : ℝ) * w * t ^ 2) ((Fintype.card ι : ℝ) * a * t) := by
  simp only [federatedRateProfile, Pi.zero_apply, zero_mul, zero_add, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (Fintype.card ι : ℝ))]
  simp only [mul_assoc]

private theorem homogeneousCappedRadius_additive_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (w a h : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    federatedCappedRadius (ι := ι) 0 (fun _ => w) (fun _ => a) h ^ 2 =
      if w = 0 ∨ a = 0 then h ^ 2 else
        min (h ^ 2) (max ((Fintype.card ι : ℝ) * w)⁻¹ (((Fintype.card ι : ℝ) * a)⁻¹ ^ 2)) := by
  by_cases hz : w = 0 ∨ a = 0
  · rw [ite_eq_left hz, federatedCappedRadius,
      federatedRateThreshold_eq_top_of_zero (ι := ι) 0 (fun _ => w) (fun _ => a)]
    · simp [ENNReal.toReal_ofReal hh]
    · intro t ht
      rw [homogeneousProfile_additive]
      rcases hz with hw0 | ha0
      · simp [hw0, min_eq_left (show 0 ≤ (Fintype.card ι : ℝ) * a * t by positivity)]
      · simp [ha0, min_eq_right (show 0 ≤ (Fintype.card ι : ℝ) * w * t ^ 2 by positivity)]
  · rw [ite_eq_right hz]
    have hw' : 0 < w := lt_of_le_of_ne hw (Ne.symm fun h => hz (.inl h))
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm fun h => hz (.inr h))
    let m := (Fintype.card ι : ℝ)
    let W := m * w
    let A := m * a
    have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
    have hW : 0 < W := mul_pos hm hw'
    have hA : 0 < A := mul_pos hm ha'
    let x := (Real.sqrt W)⁻¹
    let y := A⁻¹
    let r := max x y
    have hx : 0 < x := inv_pos.mpr (Real.sqrt_pos.2 hW)
    have hy : 0 < y := inv_pos.mpr hA
    have hr : 0 < r := hx.trans_le (le_max_left _ _)
    have hxroot : W * x ^ 2 = 1 := by
      simp [x, inv_pow, Real.sq_sqrt hW.le, hW.ne']
    have hyroot : A * y = 1 := mul_inv_cancel₀ hA.ne'
    have hroot : federatedRateProfile (ι := ι) 0 (fun _ => w) (fun _ => a) r = 1 := by
      rw [homogeneousProfile_additive]
      change min (W * r ^ 2) (A * r) = 1
      have hxle : 1 ≤ W * r ^ 2 := hxroot.ge.trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx.le hr.le).2 (le_max_left _ _)) hW.le)
      have hyle : 1 ≤ A * r := hyroot.ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le)
      apply le_antisymm _ (le_min hxle hyle)
      rcases le_total x y with hxy | hyx
      · exact (min_le_right _ _).trans (by simp [r, max_eq_right hxy, hyroot])
      · exact (min_le_left _ _).trans (by simp [r, max_eq_left hyx, hxroot])
    have hrT := federatedRateThreshold_eq_of_root (ι := ι) 0 (fun _ => w) (fun _ => a)
      (fun _ => by simp) (fun _ => hw) hr hroot
    rw [federatedCappedRadius_sq_of_threshold_eq _ _ _ hr.le hh hrT]
    have he : r ^ 2 = max (x ^ 2) (y ^ 2) := by
      rcases le_total x y with hxy | hyx
      · rw [show r = y from max_eq_right hxy, max_eq_right ((sq_le_sq₀ hx.le hy.le).2 hxy)]
      · rw [show r = x from max_eq_left hyx, max_eq_left ((sq_le_sq₀ hy.le hx.le).2 hyx)]
    rw [he, show x ^ 2 = W⁻¹ by simp only [x, inv_pow, Real.sq_sqrt hW.le]]

/-- The explicit capped homogeneous squared risk expression.
An unavailable branch has infinite uncapped risk and is represented by the interval cap. -/
def federatedHomogeneousRate (m n : ℕ) (ε δ h : ℝ) : ℝ :=
  let b := federatedMultiplicativeWeight n ε
  let w := federatedFisherWeight n δ
  let a := federatedTransportWeight n δ
  let p := if b = 0 then h ^ 2 else min (h ^ 2) ((m : ℝ) * b)⁻¹
  let q := if w = 0 ∨ a = 0 then h ^ 2 else
    min (h ^ 2) (max ((m : ℝ) * w)⁻¹ (((m : ℝ) * a)⁻¹ ^ 2))
  min p q

private theorem homogeneousWeights_nonneg (n : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ federatedMultiplicativeWeight n ε ∧
      0 ≤ federatedFisherWeight n δ ∧ 0 ≤ federatedTransportWeight n δ := by
  exact ⟨mul_nonneg (by positivity) (le_min zero_le_one (by positivity)),
    mul_nonneg (by positivity) (le_min zero_le_one (mul_nonneg hδ (Real.sqrt_nonneg _))),
    mul_nonneg (by positivity) hδ⟩

/-- The homogeneous squared rate is the minimum of the exact isolated branches.
It compares to the actual combined capped squared threshold up to a universal factor. -/
theorem federatedHomogeneousRate_compare {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (ε δ h : ℝ) (hδ : 0 ≤ δ) (hh : 0 ≤ h) :
    let b := fun _ : ι => federatedMultiplicativeWeight n ε
    let w := fun _ : ι => federatedFisherWeight n δ
    let a := fun _ : ι => federatedTransportWeight n δ
    let R := federatedCappedRadius b w a h ^ 2
    federatedHomogeneousRate (Fintype.card ι) n ε δ h ≤ 4 * R ∧
      R ≤ federatedHomogeneousRate (Fintype.card ι) n ε δ h := by
  obtain ⟨hb, hw, ha⟩ := homogeneousWeights_nonneg n ε δ hδ
  let b := fun _ : ι => federatedMultiplicativeWeight n ε
  let w := fun _ : ι => federatedFisherWeight n δ
  let a := fun _ : ι => federatedTransportWeight n δ
  have hc := federatedCappedRadius_sq_combined b w a (fun _ => hb) (fun _ => hw) (fun _ => ha) h
  have hp := federatedCappedRadius_quadratic_sq b (fun _ => hb) h ‹0 ≤ h›
  have hq := homogeneousCappedRadius_additive_sq (ι := ι)
    (federatedFisherWeight n δ) (federatedTransportWeight n δ) h hw ha ‹0 ≤ h›
  simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  have hm : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mul_eq_zero, or_iff_right hm] at hp
  dsimp only at hc ⊢
  rw [hp, hq] at hc
  exact hc

private theorem homogeneousCappedRadius_compare_fin
    {m n : ℕ} (hm : 0 < m) (ε δ h : ℝ) (hδ : 0 ≤ δ) (hh : 0 ≤ h) :
    let b := fun _ : Fin m => federatedMultiplicativeWeight n ε
    let w := fun _ : Fin m => federatedFisherWeight n δ
    let a := fun _ : Fin m => federatedTransportWeight n δ
    let R := federatedCappedRadius b w a h ^ 2
    federatedHomogeneousRate m n ε δ h ≤ 4 * R ∧
      R ≤ federatedHomogeneousRate m n ε δ h := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [Fintype.card_fin] using federatedHomogeneousRate_compare (ι := Fin m) n ε δ h hδ hh

/-- Homogeneous common-mean lower bound for every complete private transcript. -/
theorem FederatedProtocol.homogeneousCommonMean_rate_lower
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : Fin m → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => CentralScalarRecord) Message
        (fun _ : Fin m => n))
    {ε δ : ℝ} (hP : P.IsPrivate (fun _ => ε) (fun _ => δ))
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (readout : PublicSeed × (ℕ → Fin m × Message) → ℝ) (hr : Measurable readout) :
    ENNReal.ofReal ((federatedHomogeneousRate m n ε δ h / 4) /
      (4096 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2)) ≤
      ⨆ V : FederatedCommonMeanPopulation (fun _ : Fin m => n) h,
        P.readoutRisk V.siteLaw readout V.mean := by
  have hl := P.commonMeanRisk_rate_lower hP (fun _ => hn) (fun _ => hε) (fun _ => hδ)
    h hh hh1 readout hr
  have hc := (homogeneousCappedRadius_compare_fin (n := n) hm ε δ h hδ hh.le).1
  dsimp only at hl
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by simpa only [mul_comm] using hc))
    (by positivity))).trans hl

/-- Homogeneous common-mean rate attained by an actual one-round private release. -/
theorem federatedHomogeneousCommonMean_rate_upper :
    ∃ C > (0 : ℝ), ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ {ε δ h : ℝ},
      0 ≤ ε → 0 ≤ δ → δ ≤ 1 → 0 ≤ h → h ≤ 1 →
      FederatedParallelAttainable
        (fun V : FederatedCommonMeanPopulation (fun _ : Fin m => n) h => V.siteLaw)
        FederatedCommonMeanPopulation.mean (fun _ => ε) (fun _ => δ)
        (C * federatedHomogeneousRate m n ε δ h) := by
  obtain ⟨C, hC, hu⟩ := federatedCommonMean_rate_upper
  refine ⟨C, hC, fun {m n} hm hn {ε δ h} hε hδ hδ1 hh hh1 => ?_⟩
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have H := hu (fun _ : Fin m => n) (fun _ => ε) (fun _ => δ) h
    (fun _ => hn) (fun _ => hε) (fun _ => ⟨hδ, hδ1⟩) hh hh1
  have hc := (homogeneousCappedRadius_compare_fin (n := n) hm ε δ h hδ hh).2
  exact federatedParallelAttainable_mono _ _ _ _ (mul_le_mul_of_nonneg_left hc hC.le) H

/-- The three additive-dominated terms with the correct zero-defect convention. -/
def federatedHomogeneousBalancedRate (m n : ℕ) (δ h : ℝ) : ℝ :=
  if δ = 0 then h ^ 2 else min (h ^ 2)
    (((m : ℝ) * n)⁻¹ + ((m : ℝ) * n * δ * Real.sqrt n)⁻¹ +
      (((m : ℝ) * n * δ)⁻¹ ^ 2))

private theorem balancedMultiplicity_le (n : ℕ) {ε δ A₀ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hA₀ : 0 ≤ A₀) (hdom : Real.exp ε - 1 ≤ A₀ * δ) :
    let C := max 1 (A₀ ^ 2)
    let b := federatedMultiplicativeWeight n ε
    let w := federatedFisherWeight n δ
    let a := federatedTransportWeight n δ
    b ≤ C * w ∧ b ≤ C * a ^ 2 := by
  dsimp only
  let C := max 1 (A₀ ^ 2)
  let a := federatedTransportWeight n δ
  let b := federatedMultiplicativeWeight n ε
  let w := federatedFisherWeight n δ
  change b ≤ C * w ∧ b ≤ C * a ^ 2
  have hC1 : 1 ≤ C := le_max_left _ _
  have hε' : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 (Real.one_le_exp hε)
  have hb : b ≤ A₀ ^ 2 * a ^ 2 := by
    calc
      b ≤ (n : ℝ) * ((n : ℝ) * (Real.exp ε - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (n : ℝ) * ((n : ℝ) * (A₀ * δ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε' (mul_nonneg hA₀ hδ)).2 hdom) (by positivity))
          (by positivity)
      _ = A₀ ^ 2 * a ^ 2 := by unfold a federatedTransportWeight; ring
  have ha := hb.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) (sq_nonneg a))
  refine ⟨?_, ha⟩
  by_cases hcut : δ * Real.sqrt n ≤ 1
  · apply ha.trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC1)
    calc
      a ^ 2 = (n : ℝ) * (δ * Real.sqrt n) ^ 2 := by
        unfold a federatedTransportWeight
        rw [mul_pow δ, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
        ring
      _ ≤ w := by
        unfold w federatedFisherWeight
        rw [min_eq_right hcut]
        have hs : (δ * Real.sqrt n) ^ 2 ≤ δ * Real.sqrt n := by
          rw [pow_two]
          exact mul_le_of_le_one_left (mul_nonneg hδ (Real.sqrt_nonneg (n : ℝ))) hcut
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  · have hb1 : b ≤ (n : ℝ) := by
      unfold b federatedMultiplicativeWeight
      calc
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = _ := mul_one _
    have hw1 : w = (n : ℝ) := by unfold w federatedFisherWeight; rw [min_eq_left (le_of_not_ge hcut), mul_one]
    rw [hw1]
    exact hb1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ (n : ℝ)))

private theorem min_scale_le {H T C : ℝ} (hH : 0 ≤ H) (hC : 1 ≤ C) :
    min H (C * T) ≤ C * min H T := by
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
  exact min_le_min (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hH) le_rfl

private theorem inv_le_mul_inv_of_le_mul {C x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ C * y) : y⁻¹ ≤ C * x⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hx).2
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hy).2 hxy

private theorem homogeneousRate_zero (m n : ℕ) (h : ℝ) :
    federatedHomogeneousRate m n 0 0 h = h ^ 2 := by
  simp [federatedHomogeneousRate, federatedMultiplicativeWeight, federatedTransportWeight]

/-- The additive-dominated formula compares to the true mixed scale and
also bounds the rate with the pure additive privacy guarantee. -/
theorem federatedHomogeneousBalancedRate_compare {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {ε δ A₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hA₀ : 0 ≤ A₀) (hdom : Real.exp ε - 1 ≤ A₀ * δ)
    (h : ℝ) :
    let C := max 1 (A₀ ^ 2)
    federatedHomogeneousRate m n 0 δ h ≤ federatedHomogeneousBalancedRate m n δ h ∧
      federatedHomogeneousBalancedRate m n δ h ≤ 3 * C * federatedHomogeneousRate m n ε δ h := by
  dsimp only
  let C := max 1 (A₀ ^ 2)
  have hC : 1 ≤ C := le_max_left _ _
  by_cases hd0 : δ = 0
  · subst δ
    have he : ε = 0 := by
      apply Real.exp_injective
      rw [Real.exp_zero]
      have hl := Real.one_le_exp hε
      simp only [mul_zero] at hdom
      linarith
    simp only [he, homogeneousRate_zero, federatedHomogeneousBalancedRate, if_true]
    refine ⟨le_rfl, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 3 * C by linarith) (sq_nonneg h)
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hd0)
  let b := federatedMultiplicativeWeight n ε
  let w := federatedFisherWeight n δ
  let a := federatedTransportWeight n δ
  let B := (m : ℝ) * b
  let W := (m : ℝ) * w
  let A := (m : ℝ) * a
  let U := (m : ℝ) * n
  let V := (m : ℝ) * n * δ * Real.sqrt n
  let Z := max W⁻¹ (A⁻¹ ^ 2)
  let S := U⁻¹ + V⁻¹ + A⁻¹ ^ 2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 < w := mul_pos hn' (lt_min zero_lt_one (mul_pos hd (Real.sqrt_pos.2 hn')))
  have ha : 0 < a := mul_pos hn' hd
  have hW : 0 < W := mul_pos hm' hw
  have hA : 0 < A := mul_pos hm' ha
  have hU : 0 < U := mul_pos hm' hn'
  have hV : 0 < V := mul_pos (mul_pos hU hd) (Real.sqrt_pos.2 hn')
  have hwidth : W = min U V := by
    dsimp [W, w, U, V, federatedFisherWeight]
    rw [← mul_assoc (m : ℝ), mul_min_of_nonneg _ _ (by positivity), mul_one]
    congr 1
    ring
  have hW_inv : W⁻¹ = max U⁻¹ V⁻¹ := by
    rw [hwidth]
    rcases le_total U V with hUV | hVU
    · rw [min_eq_left hUV, max_eq_left ((inv_le_inv₀ hV hU).2 hUV)]
    · rw [min_eq_right hVU, max_eq_right ((inv_le_inv₀ hU hV).2 hVU)]
  have hZS : Z ≤ S := by
    dsimp [Z, S]
    rw [hW_inv]
    have hu : 0 ≤ U⁻¹ := inv_nonneg.mpr hU.le
    have hv : 0 ≤ V⁻¹ := inv_nonneg.mpr hV.le
    have hz : 0 ≤ A⁻¹ ^ 2 := sq_nonneg _
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hSZ : S ≤ 3 * Z := by
    have hl : max U⁻¹ V⁻¹ ≤ Z := by rw [← hW_inv]; exact le_max_left _ _
    have hu : U⁻¹ ≤ Z := (le_max_left _ _).trans hl
    have hv : V⁻¹ ≤ Z := (le_max_right _ _).trans hl
    have hz : A⁻¹ ^ 2 ≤ Z := le_max_right _ _
    dsimp [S]
    linarith
  have heAdd : federatedHomogeneousRate m n 0 δ h = min (h ^ 2) Z := by
    dsimp only [federatedHomogeneousRate]
    rw [show federatedMultiplicativeWeight n 0 = 0 by simp [federatedMultiplicativeWeight],
      ite_eq_left rfl, ite_eq_right (show ¬(w = 0 ∨ a = 0) from not_or.mpr ⟨hw.ne', ha.ne'⟩)]
    change min (h ^ 2) (min (h ^ 2) Z) = min (h ^ 2) Z
    exact min_eq_right (min_le_left _ _)
  have heSum : federatedHomogeneousBalancedRate m n δ h = min (h ^ 2) S := by
    unfold federatedHomogeneousBalancedRate
    rw [ite_eq_right hd0]
    have e : A = (m : ℝ) * n * δ := by unfold A a federatedTransportWeight; ring
    dsimp only [S, U, V]
    rw [e]
  have hBase : min (h ^ 2) Z ≤ C * federatedHomogeneousRate m n ε δ h := by
    by_cases hb0 : b = 0
    · have he : federatedHomogeneousRate m n ε δ h = min (h ^ 2) Z := by
        dsimp only [federatedHomogeneousRate]
        rw [ite_eq_left hb0, ite_eq_right (show ¬(w = 0 ∨ a = 0) from not_or.mpr ⟨hw.ne', ha.ne'⟩)]
        change min (h ^ 2) (min (h ^ 2) Z) = min (h ^ 2) Z
        exact min_eq_right (min_le_left _ _)
      rw [he]
      have hnonneg : 0 ≤ min (h ^ 2) Z :=
        le_min (sq_nonneg h) ((inv_nonneg.mpr hW.le).trans (le_max_left _ _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hnonneg
    · have hb : 0 < b := lt_of_le_of_ne (homogeneousWeights_nonneg n ε δ hδ).1 (Ne.symm hb0)
      have hB : 0 < B := mul_pos hm' hb
      obtain ⟨hlw, hla⟩ := balancedMultiplicity_le n hε hδ hA₀ hdom
      have hBW : B ≤ C * W := by
        dsimp only [B, W]
        calc
          _ ≤ (m : ℝ) * (C * w) := mul_le_mul_of_nonneg_left hlw hm'.le
          _ = _ := by ring
      have hBA : B ≤ C * A ^ 2 := by
        dsimp only [B, A]
        calc
          _ ≤ (m : ℝ) * (C * a ^ 2) := mul_le_mul_of_nonneg_left hla hm'.le
          _ ≤ (m : ℝ) ^ 2 * (C * a ^ 2) := mul_le_mul_of_nonneg_right
            (by nlinarith) (mul_nonneg (zero_le_one.trans hC) (sq_nonneg a))
          _ = _ := by ring
      have hZ : Z ≤ C * B⁻¹ := by
        dsimp only [Z]
        rw [inv_pow]
        exact max_le (inv_le_mul_inv_of_le_mul hB hW hBW) (inv_le_mul_inv_of_le_mul hB (sq_pos_of_pos hA) hBA)
      unfold federatedHomogeneousRate
      dsimp only
      rw [ite_eq_right hb0, ite_eq_right (show ¬(w = 0 ∨ a = 0) from not_or.mpr ⟨hw.ne', ha.ne'⟩)]
      change min (h ^ 2) Z ≤ C * min (min (h ^ 2) B⁻¹) (min (h ^ 2) Z)
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
      apply le_min
      · exact (min_le_min le_rfl hZ).trans (min_scale_le (sq_nonneg h) hC)
      · have hnonneg : 0 ≤ min (h ^ 2) Z :=
          le_min (sq_nonneg h) ((inv_nonneg.mpr hW.le).trans (le_max_left _ _))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hnonneg
  rw [heAdd, heSum]
  refine ⟨min_le_min le_rfl hZS, ?_⟩
  calc
    _ ≤ min (h ^ 2) (3 * Z) := min_le_min le_rfl hSZ
    _ ≤ 3 * min (h ^ 2) Z := min_scale_le (sq_nonneg h) (by norm_num)
    _ ≤ 3 * (C * federatedHomogeneousRate m n ε δ h) := mul_le_mul_of_nonneg_left hBase (by norm_num)
    _ = _ := by ring

/-- The additive-dominated homogeneous lower bound permits arbitrary public
interaction under the original common multiplicative and additive budgets. -/
theorem FederatedProtocol.homogeneousBalancedCommonMean_rate_lower
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : Fin m → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => CentralScalarRecord) Message
        (fun _ : Fin m => n))
    {ε δ A₀ : ℝ} (hP : P.IsPrivate (fun _ => ε) (fun _ => δ))
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hA₀ : 0 ≤ A₀) (hdom : Real.exp ε - 1 ≤ A₀ * δ)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (readout : PublicSeed × (ℕ → Fin m × Message) → ℝ) (hr : Measurable readout) :
    ENNReal.ofReal ((federatedHomogeneousBalancedRate m n δ h / (3 * max 1 (A₀ ^ 2)) / 4) /
      (4096 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2)) ≤
      ⨆ V : FederatedCommonMeanPopulation (fun _ : Fin m => n) h,
        P.readoutRisk V.siteLaw readout V.mean := by
  have hcompare := (federatedHomogeneousBalancedRate_compare hm hn hε hδ hA₀ hdom h).2
  have hC : 0 < 3 * max 1 (A₀ ^ 2) := by positivity
  have hl : federatedHomogeneousBalancedRate m n δ h / (3 * max 1 (A₀ ^ 2)) ≤
      federatedHomogeneousRate m n ε δ h := by
    exact (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hcompare)
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hl (by norm_num)) (by positivity))).trans
      (P.homogeneousCommonMean_rate_lower hm hn hP hε hδ hh hh1 readout hr)

/-- An actual one-round release with no multiplicative privacy budget attains
the additive-dominated homogeneous risk expression. -/
theorem federatedHomogeneousBalancedCommonMean_rate_upper :
    ∃ C > (0 : ℝ), ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ {δ h : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 →
      0 ≤ h → h ≤ 1 →
      FederatedParallelAttainable
        (fun V : FederatedCommonMeanPopulation (fun _ : Fin m => n) h => V.siteLaw)
        FederatedCommonMeanPopulation.mean 0 (fun _ => δ)
        (C * federatedHomogeneousBalancedRate m n δ h) := by
  obtain ⟨C, hC, hu⟩ := federatedHomogeneousCommonMean_rate_upper
  refine ⟨C, hC, fun {m n} hm hn {δ h} hδ hδ1 hh hh1 => ?_⟩
  have H := hu hm hn (ε := 0) le_rfl hδ (hδ1.trans (by norm_num)) hh hh1
  have hc := (federatedHomogeneousBalancedRate_compare hm hn (ε := 0) (A₀ := 0)
    le_rfl hδ le_rfl (by simp) h).1
  exact federatedParallelAttainable_mono _ _ _ _ (mul_le_mul_of_nonneg_left hc hC.le) H

/-- The largest uncapped term in the additive-dominated expression at positive defect. -/
theorem federatedHomogeneousBalancedRate_regimes {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    let s := ((m : ℝ) * n)⁻¹
    let f := ((m : ℝ) * n * δ * Real.sqrt n)⁻¹
    let t := ((m : ℝ) * n * δ)⁻¹ ^ 2
    let x := δ * Real.sqrt n
    max s (max f t) = if 1 ≤ x then s else if 1 ≤ (m : ℝ) * x then f else t := by
  dsimp only
  let s := ((m : ℝ) * n)⁻¹
  let f := ((m : ℝ) * n * δ * Real.sqrt n)⁻¹
  let t := ((m : ℝ) * n * δ)⁻¹ ^ 2
  let x := δ * Real.sqrt n
  let y := (m : ℝ) * x ^ 2
  change max s (max f t) = if 1 ≤ x then s else if 1 ≤ (m : ℝ) * x then f else t
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < x := mul_pos hδ (Real.sqrt_pos.2 hn0)
  have hy : 0 < y := mul_pos hm0 (sq_pos_of_pos hx)
  have hs : 0 ≤ s := by unfold s; positivity
  have hf : f = s / x := by
    have he : (m : ℝ) * n * δ * Real.sqrt n = ((m : ℝ) * n) * x := by unfold x; ring
    unfold f
    rw [he, mul_inv, div_eq_mul_inv]
  have ht : t = s / y := by
    have he : ((m : ℝ) * n * δ) ^ 2 = ((m : ℝ) * n) * y := by
      unfold y x
      rw [mul_pow δ, Real.sq_sqrt hn0.le]
      ring
    unfold t
    rw [inv_pow, he, mul_inv, div_eq_mul_inv]
  have hdiv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ≤ q) :
      s / q ≤ s / p := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hq hp).2 h) hs
  have hY : y = ((m : ℝ) * x) * x := by unfold y; ring
  by_cases h1 : 1 ≤ x
  · have h1y : 1 ≤ y := by
      have h1x : 1 ≤ (m : ℝ) * x := by
        simpa only [one_mul] using mul_le_mul hm1 h1 zero_le_one hm0.le
      rw [hY]
      simpa only [one_mul] using mul_le_mul h1x h1 zero_le_one (zero_le_one.trans h1x)
    have hfs : f ≤ s := by rw [hf]; simpa only [div_one] using hdiv zero_lt_one hx h1
    have hts : t ≤ s := by rw [ht]; simpa only [div_one] using hdiv zero_lt_one hy h1y
    rw [ite_eq_left h1, max_eq_left (max_le hfs hts)]
  · have hsf : s ≤ f := by
      rw [hf]
      simpa only [div_one] using hdiv hx zero_lt_one (le_of_not_ge h1)
    rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ (m : ℝ) * x
    · have hxy : x ≤ y := by
        rw [hY]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 hx.le
      have htf : t ≤ f := by rw [ht, hf]; exact hdiv hx hy hxy
      rw [ite_eq_left h2, max_eq_left htf, max_eq_right hsf]
    · have hyx : y ≤ x := by
        rw [hY]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_not_ge h2) hx.le
      have hft : f ≤ t := by rw [ht, hf]; exact hdiv hy hx hyx
      rw [ite_eq_right h2, max_eq_right hft, max_eq_right (hsf.trans hft)]

section ZeroBudget

open Set

universe uZero

variable {ι : Type uZero} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]
  {n : ι → ℕ} {PublicSeed Message : Type*}
  [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]

private theorem federatedOutputLaw_siteUpdate_eq_zero
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => CentralScalarRecord) Message n)
    (hP : P.IsPrivate 0 0)
    (μ : (i : ι) → Measure (Dataset CentralScalarRecord (n i)))
      [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (ν : Measure (Dataset CentralScalarRecord (n i))) [IsProbabilityMeasure ν] :
    P.outputLaw (Function.update μ i ν) = P.outputLaw μ := by
  let M := P.averagedSiteMechanism μ i
  have hM : IsApproxDP M 0 0 := P.averagedSiteMechanism_private μ hP i
  let T : Dataset CentralScalarRecord (n i) := fun _ => ⟨0,by norm_num,by norm_num⟩
  have hfixed (S : Dataset CentralScalarRecord (n i)) : M.kernel S = M.kernel T := by
    ext E hE
    have ha := IsApproxDP.dataset_chain_bound_zero_epsilon M hM le_rfl S T E hE
    have hb := IsApproxDP.dataset_chain_bound_zero_epsilon M hM le_rfl T S E hE
    simp only [approxDPDefect, ENNReal.ofReal_zero, zero_mul, add_zero] at ha hb
    exact ha.antisymm hb
  conv_rhs => rw [← Function.update_eq_self i μ]
  rw [← P.averagedSiteMechanism_output μ i ν, ← P.averagedSiteMechanism_output μ i (μ i)]
  change ν.bind M.kernel = (μ i).bind M.kernel
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.bind_apply hE (Kernel.aemeasurable _)]
  simp only [hfixed, lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 600000 in
private theorem federatedOutputLaw_eq_zero
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => CentralScalarRecord) Message n)
    (hP : P.IsPrivate 0 0)
    (μ ν : (i : ι) → Measure (Dataset CentralScalarRecord (n i)))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    P.outputLaw ν = P.outputLaw μ := by
  let law (s : Finset ι) (i : ι) := if i ∈ s then ν i else μ i
  have hprob (s : Finset ι) (i : ι) : IsProbabilityMeasure (law s i) := by
    unfold law
    split_ifs <;> infer_instance
  have h (s : Finset ι) : P.outputLaw (law s) = P.outputLaw μ := by
    induction s using Finset.induction_on with
    | empty => simp [law]
    | insert a s has hs =>
      have he : law (insert a s) = Function.update (law s) a (ν a) := by
        funext i
        by_cases hi : i = a
        · subst i
          simp [law]
        · simp [law,hi,Function.update_of_ne]
      rw [he]
      letI : ∀ i, IsProbabilityMeasure (law s i) := hprob s
      exact (federatedOutputLaw_siteUpdate_eq_zero P hP (law s) a (ν a)).trans hs
  simpa [law] using h Finset.univ

private def federatedCommonMeanPopulation_const (n : ι → ℕ) {h θ : ℝ}
    (hθ : θ ∈ Icc (-h) h) (hh : h ≤ 1) :
    FederatedCommonMeanPopulation n h := by
  let x : CentralScalarRecord := ⟨θ, by linarith [hθ.1], hθ.2.trans hh⟩
  exact ⟨θ,hθ,fun _ _ => ⟨Measure.dirac x,inferInstance⟩,fun _ _ => by
    change (∫ z, z.val ∂Measure.dirac x) = θ
    rw [integral_dirac]⟩

/-- With zero privacy budgets, even arbitrary public interaction has worst
squared risk at least the exact squared radius. -/
theorem FederatedProtocol.commonMeanRisk_zero_lower
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => CentralScalarRecord) Message n)
    (hP : P.IsPrivate 0 0) {h : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (g : PublicSeed × (ℕ → ι × Message) → ℝ) (hg : Measurable g) :
    ENNReal.ofReal (h^2) ≤
      ⨆ V : FederatedCommonMeanPopulation n h, P.readoutRisk V.siteLaw g V.mean := by
  let Vplus := federatedCommonMeanPopulation_const n (show h ∈ Icc (-h) h from ⟨by linarith,le_rfl⟩) hh₁
  let Vminus := federatedCommonMeanPopulation_const n (show -h ∈ Icc (-h) h from ⟨le_rfl,by linarith⟩) hh₁
  let Q := P.outputLaw Vplus.siteLaw
  let R := ⨆ V : FederatedCommonMeanPopulation n h, P.readoutRisk V.siteLaw g V.mean
  have hsame : P.outputLaw Vminus.siteLaw = P.outputLaw Vplus.siteLaw :=
    federatedOutputLaw_eq_zero P hP Vplus.siteLaw Vminus.siteLaw
  have hplus : (∫⁻ z, ENNReal.ofReal ((g z-h)^2) ∂Q) ≤ R := by
    have hx := le_iSup (fun V : FederatedCommonMeanPopulation n h => P.readoutRisk V.siteLaw g V.mean) Vplus
    change P.readoutRisk Vplus.siteLaw g h ≤ R at hx
    simpa only [FederatedProtocol.readoutRisk,metricSquaredLoss,Real.dist_eq,sq_abs,Q] using hx
  have hminus : (∫⁻ z, ENNReal.ofReal ((g z-(-h))^2) ∂Q) ≤ R := by
    have hx := le_iSup (fun V : FederatedCommonMeanPopulation n h => P.readoutRisk V.siteLaw g V.mean) Vminus
    change P.readoutRisk Vminus.siteLaw g (-h) ≤ R at hx
    simpa only [FederatedProtocol.readoutRisk,metricSquaredLoss,Real.dist_eq,sq_abs,Q,hsame] using hx
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
  calc
    _ = ENNReal.ofReal (2*h^2) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),ENNReal.ofReal_ofNat]
    _ = ∫⁻ _ : PublicSeed × (ℕ → ι × Message), ENNReal.ofReal (2*h^2) ∂Q := by
      haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.outputLaw Vplus.siteLaw))
      simp
    _ ≤ ∫⁻ z, ENNReal.ofReal ((g z-h)^2) + ENNReal.ofReal ((g z-(-h))^2) ∂Q := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (g z)])
    _ ≤ _ := by
      rw [lintegral_add_left ((hg.sub_const h).pow_const _).ennreal_ofReal, two_mul]
      exact add_le_add hplus hminus

/-- Reporting zero attains the exact squared radius at zero budgets. -/
theorem federatedCommonMean_zero_upper [Nonempty ι] (n : ι → ℕ) {h : ℝ} : 0 ≤ h →
    FederatedParallelAttainable
      (fun V : FederatedCommonMeanPopulation n h => V.siteLaw)
      FederatedCommonMeanPopulation.mean 0 0 (h^2) := fun _ =>
  federatedParallelAttainable_center _ _ _ _ (fun _ => le_rfl) 0 h
    (fun V => by simpa using V.mean_mem)

end ZeroBudget

end FormalDP
