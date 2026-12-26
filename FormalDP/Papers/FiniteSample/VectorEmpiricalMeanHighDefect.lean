import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanProduct
import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.PrivateStatistics.ApproximateDPTV

/-! Uniform near-unit-defect lower bounds for the empirical-mean restriction. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem vectorScoreOutputKernel_apply_eq_productRelease {d n : ℕ} {Y : Type*}
    [MeasurableSpace Y] (M : Mechanism (VectorSignRecord d) Y n) (t : Fin d → ℝ) :
    vectorScoreOutputKernel M t = vectorSignProductReleaseLaw M t := by
  rw [vectorScoreOutputKernel, Kernel.comp_apply]
  rfl

/-- The two local privacy comparisons of neighboring product means imply
the exact sharp adjacent TV bound for the empirical-mean release. -/
theorem vectorSignProductReleaseLaw_localTV {d n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (hn : 0 < n) (M : Mechanism (VectorSignRecord d) Y n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (hMe : IsVectorEmpiricalMeanRelease vectorSignRecordValue M)
    (t u : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1 / 2) (hu : ∀ j, |u j| ≤ 1 / 2)
    (htu : ∀ j, (n : ℝ) * |t j - u j| ≤ 1 / 8) :
    probabilityTV (vectorScoreOutputKernel M t) (vectorScoreOutputKernel M u) ≤
      ENNReal.ofReal (approxDPAdjacentTVBound ε δ) := by
  let R (t u : Fin d → ℝ) := (∀ j, |t j| ≤ 1 / 2) ∧ (∀ j, |u j| ≤ 1 / 2) ∧
    ∀ j, (n : ℝ) * |t j - u j| ≤ 1 / 8
  obtain ⟨K, _, hK⟩ := hMe
  have h : IsApproxDPKernel (vectorScoreOutputKernel M) R ε δ := by
    intro t u htu A hA
    rw [vectorScoreOutputKernel_apply_eq_productRelease, vectorScoreOutputKernel_apply_eq_productRelease]
    exact vectorSignProductReleaseLaw_localPrivacy hn M K hK hε hδ hM t u
      htu.1 htu.2.1 htu.2.2 A hA
  exact IsApproxDPKernel.probabilityTV_le_of_symmetric (vectorScoreOutputKernel M) h (by
    intro t u ht
    refine ⟨ht.2.1, ht.1, fun j => ?_⟩
    simpa only [abs_sub_comm (u j) (t j)] using ht.2.2 j) hδ ⟨ht, hu, htu⟩

/-- A binary clipped packing yields the sharp one-step privacy testing
factor (1−δ)/(e^ε+1), valid even as the defect tends to one. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_binaryPacking
    (d n k : ℕ) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (hsize : 2 * (k : ℝ) * Real.log 2 < (d : ℝ) / 1152)
    {h ε δ : ℝ} (hh : 0 < h) (hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2)
    (hstep : (n : ℝ) * (2 * h) ≤ 1 / 8)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (hM : IsApproxDP M ε δ) (hMe : IsVectorEmpiricalMeanRelease vectorSignRecordValue M) :
    ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ 1 / 2) ∧
      ENNReal.ofReal ((d : ℝ) * h ^ 2 * (k : ℝ) *
        ((1 - δ) / (Real.exp ε + 1)) / 192) ≤
        mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
          (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw θ)) := by
  classical
  let U := Fin k → Fin 2
  obtain ⟨θ, hθ, hshift, hsep⟩ := exists_clippedVectorSign_packing d k 2 hd hk (by decide)
    (by simpa only [Nat.cast_ofNat] using hsize) hh hcap
  let μ (v : U) : E d := WithLp.toLp 2 (θ v)
  let Q (v : U) : Measure (E d) := vectorScoreOutputKernel M (θ v)
  let C := (d : ℝ) * h ^ 2 / 192
  let e := (1 - δ) / (Real.exp ε + 1)
  have hC : 0 ≤ C := by positivity
  have hsep' (u v : U) : 4 * C * (hammingDist u v : ℝ) ≤ ‖μ u - μ v‖ ^ 2 := by
    convert hsep u v using 1
    dsimp [C]
    ring
  have hsuccess (decode : E d → U) (hdecode : Measurable decode) (j : Fin k) :
      (∑ u, (Q u).real {z | decode z j = u j}) / (Fintype.card U : ℝ) ≤ 1 - e := by
    apply uniform_finite_tuple_average_le j
    intro u
    simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, Function.update_self]
    let A : Set (E d) := {z | decode z j = (1 : Fin 2)}
    let B : Set (E d) := {z | decode z j = (0 : Fin 2)}
    have hA : MeasurableSet A :=
      (((measurable_pi_apply j).comp hdecode) (measurableSet_singleton _))
    have hB : Aᶜ = B := by
      ext z
      change (¬decode z j = (1 : Fin 2)) ↔ decode z j = (0 : Fin 2)
      generalize decode z j = x
      fin_cases x <;> decide
    let u₀ := Function.update u j (0 : Fin 2)
    let u₁ := Function.update u j (1 : Fin 2)
    have hdist (l : Fin d) : (n : ℝ) * |θ u₁ l - θ u₀ l| ≤ 1 / 8 := by
      have hx := hshift u₀ j (1 : Fin 2) l
      change |θ (Function.update (Function.update u j (0 : Fin 2)) j (1 : Fin 2)) l - θ u₀ l| ≤ _ at hx
      rw [Function.update_idem] at hx
      exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hstep
    have htv : probabilityTV (Q u₁) (Q u₀) ≤
        ENNReal.ofReal (approxDPAdjacentTVBound ε δ) :=
      vectorSignProductReleaseLaw_localTV hn M hε hδ hM hMe (θ u₁) (θ u₀) (hθ _) (hθ _) hdist
    have hb : 0 ≤ approxDPAdjacentTVBound ε δ := by
      unfold approxDPAdjacentTVBound
      exact div_nonneg (by linarith [Real.one_le_exp hε]) (by positivity)
    have habs : |(Q u₁).real A - (Q u₀).real A| ≤ approxDPAdjacentTVBound ε δ :=
      (ENNReal.ofReal_le_ofReal_iff hb).1 ((probabilityTV_event_le (Q u₁) (Q u₀) A hA).trans htv)
    have hcomp := measureReal_add_measureReal_compl (μ := Q u₀) hA
    rw [hB, probReal_univ] at hcomp
    change ((Q u₀).real B + (Q u₁).real A) / 2 ≤ 1 - e
    have he : approxDPAdjacentTVBound ε δ = 1 - 2 * e := by
      unfold approxDPAdjacentTVBound e
      field_simp
      ring
    rw [he] at habs
    linarith [(abs_le.mp habs).2]
  obtain ⟨u, hu⟩ := exists_metricSquaredLoss_lower_of_uniform_recovery μ Q hC hsep' (e := e) hsuccess
  refine ⟨θ u, hθ u, ?_⟩
  have eC : C * (k : ℝ) * e = (d : ℝ) * h ^ 2 * (k : ℝ) * e / 192 := by dsimp [C]; ring
  rw [eC] at hu
  change _ ≤ ∫⁻ z, metricSquaredLoss (WithLp.toLp 2 (θ u) : E d) z
    ∂vectorScoreOutputKernel M (θ u) at hu
  rw [vectorScoreOutputKernel_apply_eq_productRelease] at hu
  change _ ≤ ∫⁻ z, metricSquaredLoss (WithLp.toLp 2 (θ u) : E d) z
    ∂iidOutputLaw M (vectorScoreRowLaw (θ u)) at hu
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at hu
  rwa [vectorScoreRowLaw_mean _ (fun j => (hθ u j).trans (by norm_num))]

private theorem vectorEmpiricalMean_largeDefect_privacyTerm_le (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 1 / 2 < δ) :
    min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2) ≤
      16 * min 1 ((d : ℝ) / (n : ℝ) ^ 2) := by
  let a := Real.exp ε - 1
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let q := (d : ℝ) / (n : ℝ) ^ 2
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp hε)
  have ha₂ : a ≤ 2 := by
    have h := (Real.exp_le_exp.mpr hε1).trans Real.exp_one_lt_three.le
    dsimp [a]
    linarith
  have hL : (n : ℝ) / 2 ≤ L := by
    calc
      _ = (n : ℝ) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ a + δ) hnR.le
  have hJ : J ≤ 4 := by
    have hδp : 0 < δ := by linarith
    unfold J vectorMeanPrivacyLog
    rw [ite_eq_right hδp.ne']
    apply (min_le_right _ _).trans
    unfold relativeGaussianLog
    change 1 + max 0 (Real.log (a / δ)) ≤ 4
    have hx : 0 ≤ a / δ := div_nonneg ha hδp.le
    rcases hx.eq_or_lt with hx | hx
    · simp [← hx]
    have hx₄ : a / δ ≤ 4 := (div_le_iff₀ hδp).2 (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hx
    have hh : max 0 (Real.log (a / δ)) ≤ 3 := max_le (by norm_num) (by linarith)
    linarith
  have hp : (d : ℝ) * J / L ^ 2 ≤ 16 * q := by
    have hLsq : ((n : ℝ) / 2) ^ 2 ≤ L ^ 2 :=
      (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ (n : ℝ) / 2).trans hL)).2 hL
    calc
      _ ≤ ((d : ℝ) * 4) / L ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) (sq_nonneg _)
      _ ≤ ((d : ℝ) * 4) / ((n : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLsq
      _ = _ := by dsimp [q]; ring
  rcases le_total q 1 with hq | hq
  · rw [min_eq_right hq]
    exact (min_le_right _ _).trans hp
  · rw [min_eq_left hq]
    exact (min_le_left _ _).trans (by norm_num)

private theorem exists_vectorEmpiricalMean_binaryPacking_parameters (d n : ℕ)
    (hd : 8192 ≤ d) (hn : 0 < n) :
    ∃ (k : ℕ) (h : ℝ), 0 < k ∧ 0 < h ∧
      2 * (k : ℝ) * Real.log 2 < (d : ℝ) / 1152 ∧
      h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2 ∧ (n : ℝ) * (2 * h) ≤ 1 / 8 ∧
      min 1 ((d : ℝ) / (n : ℝ) ^ 2) / 2097152 ≤ (k : ℝ) * h ^ 2 := by
  let k := d / 4096
  have hde : 4096 * k + d % 4096 = d := Nat.div_add_mod d 4096
  have hmod : d % 4096 < 4096 := Nat.mod_lt d (by decide)
  have hk : 0 < k := by omega
  have hku : 4096 * k ≤ d := by omega
  have hkl : d ≤ 8192 * k := by omega
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let h₁ := 1 / (20 * Real.sqrt (k : ℝ))
  let h₂ := 1 / (16 * (n : ℝ))
  let h := min h₁ h₂
  have hh₁ : 0 < h₁ := by dsimp [h₁]; positivity
  have hh₂ : 0 < h₂ := by dsimp [h₂]; positivity
  refine ⟨k, h, hk, lt_min hh₁ hh₂, ?_, ?_, ?_, ?_⟩
  · have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk' : 4096 * (k : ℝ) ≤ d := by exact_mod_cast hku
    have h₀ := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
    linarith only [h₀, hk', hdR]
  · calc
      _ ≤ h₁ * (10 * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by dsimp [h₁]; field_simp; norm_num
  · calc
      _ ≤ (n : ℝ) * (2 * h₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hnR.le
      _ = _ := by dsimp [h₂]; field_simp; norm_num
  · have hcap₁ : (k : ℝ) * h₁ ^ 2 = 1 / 400 := by
      dsimp [h₁]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hkR.le]
      field_simp
      norm_num
    have hcap₂ : (d : ℝ) / (n : ℝ) ^ 2 / 2097152 ≤ (k : ℝ) * h₂ ^ 2 := by
      have hk' : (d : ℝ) ≤ 8192 * (k : ℝ) := by exact_mod_cast hkl
      calc
        _ ≤ (8192 * (k : ℝ)) / (n : ℝ) ^ 2 / 2097152 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hk' (sq_nonneg _)) (by norm_num)
        _ = _ := by dsimp [h₂]; ring
    rcases le_total h₁ h₂ with hle | hle
    · dsimp [h]
      rw [min_eq_left hle, hcap₁]
      linarith only [min_le_left (1 : ℝ) ((d : ℝ) / (n : ℝ)^2)]
    · dsimp [h]
      rw [min_eq_right hle]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans hcap₂

private theorem vectorEmpiricalMean_largeDefect_privacy_lower_above_threshold
    (d n : ℕ) (hd : 8192 ≤ d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 1 / 2 < δ) (hδ1 : δ < 1)
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (hM : IsApproxDP M ε δ) (hMe : IsVectorEmpiricalMeanRelease vectorSignRecordValue M) :
    ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ 1 / 2) ∧
      ENNReal.ofReal ((d : ℝ) * (1 - δ) *
        min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2) /
          25769803776) ≤
        mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
          (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw θ)) := by
  obtain ⟨k, h, hk, hh, hsize, hcap, hstep, hp⟩ := exists_vectorEmpiricalMean_binaryPacking_parameters d n hd hn
  obtain ⟨θ, hθ, hR⟩ := exists_vectorEmpiricalMean_productRisk_ge_binaryPacking
    d n k (by omega) hn hk hsize hh hcap hstep hε (by linarith) M hM hMe
  refine ⟨θ, hθ, (ENNReal.ofReal_le_ofReal ?_).trans hR⟩
  let q := min 1 ((d : ℝ) / (n : ℝ) ^ 2)
  let a := min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)
  have ha : a ≤ 16 * q := vectorEmpiricalMean_largeDefect_privacyTerm_le d n hn hε hε1 hδ
  have hExp : Real.exp ε + 1 ≤ 4 := by
    have h := (Real.exp_le_exp.mpr hε1).trans Real.exp_one_lt_three.le
    linarith
  have hgap : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hD : (1 - δ) / 4 ≤ (1 - δ) / (Real.exp ε + 1) :=
    div_le_div_of_nonneg_left hgap (by positivity) hExp
  have hA : a / (16 * 2097152) ≤ (k : ℝ) * h ^ 2 := by
    calc
      _ ≤ (16 * q) / (16 * 2097152) := div_le_div_of_nonneg_right ha (by norm_num)
      _ = q / 2097152 := by ring
      _ ≤ _ := hp
  have tr := mul_le_mul hA hD (by positivity : 0 ≤ (1 - δ) / 4)
    (by positivity : 0 ≤ (k : ℝ) * h ^ 2)
  have htr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left tr (Nat.cast_nonneg (α := ℝ) d)) (by norm_num : (0 : ℝ) ≤ 192)
  change (d : ℝ) * (1 - δ) * a / 25769803776 ≤ _
  calc
    _ = (d : ℝ) * (a / (16 * 2097152) * ((1 - δ) / 4)) / 192 := by ring
    _ ≤ _ := htr
    _ = _ := by ring

/-- The empirical-mean lower rate at large defects is attained by product
sign populations, uniformly up to the excluded unit-defect endpoint. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_largeDefect
    (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 1 / 2 < δ) (hδ1 : δ < 1)
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (hM : IsApproxDP M ε δ) (hMe : IsVectorEmpiricalMeanRelease vectorSignRecordValue M) :
    ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ 1 / 2) ∧
      ENNReal.ofReal ((d : ℝ) *
        max (1 / (n : ℝ)) ((1 - δ) *
          min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)) /
          25769803776) ≤
      mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
        (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw θ)) := by
  let t := min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)
  let s := 1 / (n : ℝ)
  let C : ℝ := 25769803776
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hgap : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hgap₁ : 1 - δ ≤ 1 := by linarith
  have hsam: (d : ℝ) * s / C ≤ (d : ℝ) / (64 * (n : ℝ)) := by
    calc
      _ ≤ (d : ℝ) * s / 64 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num [C])
      _ = _ := by dsimp [s]; ring
  have haux (hR : (d : ℝ) * (1 - δ) * t / C ≤ (d : ℝ) / (64 * (n : ℝ))) :
      ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ 1 / 2) ∧
        ENNReal.ofReal ((d : ℝ) * max s ((1 - δ) * t) / C) ≤
        mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
          (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw θ)) := by
    obtain ⟨θ, hθ, hQ⟩ := vectorSignProductSampling_lower hn M
    refine ⟨θ, hθ, (ENNReal.ofReal_le_ofReal ?_).trans hQ⟩
    rcases le_total s ((1 - δ) * t) with hst | hst
    · rw [max_eq_right hst, ← mul_assoc]
      exact hR
    · rw [max_eq_left hst]
      exact hsam
  by_cases hd : 8192 ≤ d
  · rcases le_total ((1 - δ) * t) s with hts | hst
    · obtain ⟨θ, hθ, hQ⟩ := vectorSignProductSampling_lower hn M
      refine ⟨θ, hθ, (ENNReal.ofReal_le_ofReal ?_).trans hQ⟩
      change (d : ℝ) * max s ((1 - δ) * t) / C ≤ _
      rwa [max_eq_left hts]
    · obtain ⟨θ, hθ, hQ⟩ := vectorEmpiricalMean_largeDefect_privacy_lower_above_threshold
        d n hd hn hε hε1 hδ hδ1 M hM hMe
      refine ⟨θ, hθ, (ENNReal.ofReal_le_ofReal ?_).trans hQ⟩
      change (d : ℝ) * max s ((1 - δ) * t) / C ≤ _
      rw [max_eq_right hst, ← mul_assoc]
  · refine haux ?_
    have hD : (d : ℝ) ≤ 8192 := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hd))
    have hN : (n : ℝ) ≤ (n : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn₁ hnR.le]
    have ht : t ≤ 131072 * s := calc
      _ ≤ 16 * min 1 ((d : ℝ) / (n : ℝ)^2) :=
        vectorEmpiricalMean_largeDefect_privacyTerm_le d n hn hε hε1 hδ
      _ ≤ 16 * ((d : ℝ) / (n : ℝ)^2) := by gcongr; exact min_le_right _ _
      _ ≤ 16 * (8192 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply le_trans (b := 8192 / (n : ℝ)^2)
        · exact div_le_div_of_nonneg_right hD (by positivity)
        · exact div_le_div_of_nonneg_left (by norm_num) hnR hN
      _ = _ := by dsimp [s]; ring
    have h₁ : (1 - δ) * t ≤ 131072 * s := calc
      _ ≤ (1 - δ) * (131072 * s) := mul_le_mul_of_nonneg_left ht hgap
      _ ≤ 1 * (131072 * s) := mul_le_mul_of_nonneg_right hgap₁ (by positivity)
      _ = _ := one_mul _
    calc
      _ ≤ ((d : ℝ) * (131072 * s)) / C := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
      _ = (d : ℝ) * s / (C / 131072) := by ring
      _ ≤ (d : ℝ) * s / 64 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num [C])
      _ = _ := by dsimp [s]; ring

/-- The revised empirical-mean-only lower bound over independent-coordinate
product populations. The constant is independent of the complete budget,
including sequences whose additive defects tend to one. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_revisedRate :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      ∀ (M : Mechanism (VectorSignRecord d) (E d) n), IsApproxDP M ε δ →
        IsVectorEmpiricalMeanRelease vectorSignRecordValue M →
      ∃ P : Fin d → ProbabilityMeasure Bool,
        let Q := Measure.pi (fun j => (P j : Measure Bool))
        ENNReal.ofReal (c * (d : ℝ) *
          max (1 / (n : ℝ)) ((1 - δ) *
            min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2))) ≤
        mechanismRisk M (iidLaw Q n) (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂Q)) := by
  obtain ⟨c₀, hc₀, hlower⟩ := exists_vectorEmpiricalMean_productRisk_ge_logRate (δbar := 1/2)
    (by norm_num) (by norm_num)
  let c := min c₀ (1 / 25769803776)
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1 hΛ M hM hMe
  let s := 1 / (n : ℝ)
  let t := (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2
  let a := max s ((1 - δ) * min 1 t)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hA : 0 ≤ a := hs.trans (le_max_left _ _)
  by_cases hb : δ ≤ 1 / 2
  · obtain ⟨P, hP⟩ := hlower d n hd hn ε δ hε hε1 hδ hb hΛ M hM hMe
    refine ⟨P, (ENNReal.ofReal_le_ofReal ?_).trans hP⟩
    have hJ : 0 ≤ vectorMeanPrivacyLog d ε δ := by
      unfold vectorMeanPrivacyLog
      split_ifs
      · positivity
      · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have ht' : (1 - δ) * min 1 t ≤ min 1 t := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 by linarith) (le_min zero_le_one ht)
    have ham : a ≤ min 1 (s + t) := by
      apply max_le
      · apply le_min
        · dsimp [s]
          exact (div_le_one₀ (by positivity)).2 hnR
        · linarith
      · exact ht'.trans (min_le_min le_rfl (by linarith))
    change c * (d : ℝ) * a ≤ c₀ * (d : ℝ) * min 1 (s + t)
    have hC : c * (d : ℝ) ≤ c₀ * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact mul_le_mul hC ham hA (by positivity)
  · obtain ⟨θ, _, hθ⟩ := exists_vectorEmpiricalMean_productRisk_ge_largeDefect d n hn
      hε hε1 (lt_of_not_ge hb) hδ1 M hM hMe
    obtain ⟨P, hP⟩ := vectorScoreRowLaw_product θ
    rw [hP] at hθ
    refine ⟨P, (ENNReal.ofReal_le_ofReal ?_).trans hθ⟩
    have hC : c ≤ 1 / 25769803776 := min_le_right _ _
    change c * (d : ℝ) * a ≤ (d : ℝ) * a / 25769803776
    calc
      _ = c * ((d : ℝ) * a) := by ring
      _ ≤ (1 / 25769803776 : ℝ) * ((d : ℝ) * a) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring

/-- Uniform lower bound for the complete empirical-mean-only sign-cube
minimax risk, with the revised multiplicative defect factor. -/
theorem vectorSignEmpiricalMeanMinimaxRisk_revisedRate_lower :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      ENNReal.ofReal (c * (d : ℝ) *
        max (1 / (n : ℝ)) ((1 - δ) *
          min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2))) ≤
        vectorEmpiricalMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ := by
  obtain ⟨c, hc, hwitness⟩ := exists_vectorEmpiricalMean_productRisk_ge_revisedRate
  refine ⟨c, hc, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδ1 hΛ
  unfold vectorEmpiricalMeanMinimaxRisk constrainedMinimaxRisk
  refine le_iInf fun W => ?_
  obtain ⟨P, hP⟩ := hwitness d n hd hn ε δ hε hε1 hδ hδ1 hΛ
    W.val W.property.1 W.property.2
  apply hP.trans
  let Q : ProbabilityMeasure (VectorSignRecord d) :=
    ⟨Measure.pi (fun j => (P j : Measure Bool)), inferInstance⟩
  have hr := le_worstCaseQuadraticRisk
    (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure (VectorSignRecord d)))
    (fun P : ProbabilityMeasure (VectorSignRecord d) =>
      ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d)))
    W.val (ContinuousLinearMap.id ℝ (E d)) Set.univ Q (Set.mem_univ _)
  unfold iidQuadraticRisk quadraticRisk at hr
  dsimp only at hr
  let θ := ∫ x, vectorSignRecordValue x ∂(Q : Measure (VectorSignRecord d))
  change mechanismRisk W.val (iidLaw (Q : Measure (VectorSignRecord d)) n)
    (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) θ) ≤ _ at hr
  rwa [show quadraticLoss (ContinuousLinearMap.id ℝ (E d)) θ =
    metricSquaredLoss θ by funext z; simp [metricSquaredLoss, dist_eq_norm, quadraticLoss]] at hr

end FormalDP
