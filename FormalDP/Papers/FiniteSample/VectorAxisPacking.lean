import FormalDP.Papers.FiniteSample.VectorMean

/-! Orthogonal rare populations for the additive-dominated vector lower rates. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {k d n : ℕ}

private def rareAxisFlip (i : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  Function.update x i (!x i)

private theorem rareAxisFlip_apply_eq (i : Fin k) (x : Fin k → Bool) :
    rareAxisFlip i x i = !x i := by simp [rareAxisFlip]

private theorem rareAxisFlip_apply_ne {i j : Fin k} (h : j ≠ i) (x : Fin k → Bool) :
    rareAxisFlip i x j = x j := Function.update_of_ne h _ _

private theorem rareAxisFlip_involutive (i : Fin k) : Function.Involutive (rareAxisFlip i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst j
    simp [rareAxisFlip_apply_eq]
  · simp [rareAxisFlip_apply_ne hj]

private def rareAxisLaw (r : Fin k → Bool → X) (o : X) (p : ℝ) (hp : 0 ≤ p)
    (hkp : (k : ℝ) * p ≤ 1) (u : Fin k → Bool) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - (k : ℝ) * p) • Measure.dirac o +
    ∑ j, ENNReal.ofReal p • Measure.dirac (r j (u j)), by
    constructor
    rw [Measure.add_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem, mem_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hkp) (mul_nonneg (Nat.cast_nonneg _) hp),
      sub_add_cancel, ENNReal.ofReal_one]⟩

omit [MeasurableSingletonClass X] in
private theorem rareAxisLaw_event (r : Fin k → Bool → X) (o : X) (p : ℝ) (hp : 0 ≤ p)
    (hkp : (k : ℝ) * p ≤ 1) (u : Fin k → Bool) (A : Set X) :
    (rareAxisLaw r o p hp hkp u : Measure X) A =
      ENNReal.ofReal (1 - (k : ℝ) * p) * Measure.dirac o A +
        ∑ j, ENNReal.ofReal p * Measure.dirac (r j (u j)) A := by
  change (ENNReal.ofReal (1 - (k : ℝ) * p) • Measure.dirac o +
    ∑ j, ENNReal.ofReal p • Measure.dirac (r j (u j))) A = _
  rw [Measure.add_apply, Measure.finsetSum_apply]
  rfl

omit [MeasurableSingletonClass X] in
private theorem rareAxisLaw_tv (r : Fin k → Bool → X) (o : X) (p : ℝ) (hp : 0 ≤ p)
    (hkp : (k : ℝ) * p ≤ 1) (u : Fin k → Bool) (i : Fin k) :
    probabilityTV (rareAxisLaw r o p hp hkp u : Measure X)
      (rareAxisLaw r o p hp hkp (rareAxisFlip i u) : Measure X) ≤ ENNReal.ofReal p := by
  let P := fun u : Fin k → Bool => (rareAxisLaw r o p hp hkp u : Measure X)
  let δ := ENNReal.ofReal p
  have heq (A : Set X) : ∃ b : ℝ≥0∞,
      P u A = b + δ * Measure.dirac (r i (u i)) A ∧
      P (rareAxisFlip i u) A = b + δ * Measure.dirac (r i (!u i)) A := by
    refine ⟨ENNReal.ofReal (1 - (k : ℝ) * p) * Measure.dirac o A +
      ∑ j ∈ Finset.univ.erase i, δ * Measure.dirac (r j (u j)) A, ?_, ?_⟩
    · change (rareAxisLaw r o p hp hkp u : Measure X) A = _
      rw [rareAxisLaw_event, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_assoc]
    · change (rareAxisLaw r o p hp hkp (rareAxisFlip i u) : Measure X) A = _
      rw [rareAxisLaw_event, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← add_assoc,
        rareAxisFlip_apply_eq]
      rw [show (∑ j ∈ Finset.univ.erase i, ENNReal.ofReal p * Measure.dirac (r j (rareAxisFlip i u j)) A) =
          ∑ j ∈ Finset.univ.erase i, δ * Measure.dirac (r j (u j)) A by
        exact Finset.sum_congr rfl fun j hj => by
          rw [rareAxisFlip_apply_ne (Finset.ne_of_mem_erase hj)]]
  have hupper (a : X) (A : Set X) : δ * Measure.dirac a A ≤ δ := by
    simpa only [measure_univ, mul_one] using mul_le_mul_right (measure_mono (μ := Measure.dirac a) (subset_univ A)) δ
  have h := probabilityTV_le_of_event_affine (P u) (P (rareAxisFlip i u)) 1 δ le_rfl
    ENNReal.one_ne_top ENNReal.ofReal_ne_top
    (fun A _ => by obtain ⟨b, h₁, h₂⟩ := heq A
                   rw [h₁, h₂, one_mul, add_assoc]
                   exact add_le_add_right ((hupper _ _).trans (le_add_of_nonneg_left bot_le)) _)
    (fun A _ => by obtain ⟨b, h₁, h₂⟩ := heq A
                   rw [h₁, h₂, one_mul, add_assoc]
                   exact add_le_add_right ((hupper _ _).trans (le_add_of_nonneg_left bot_le)) _)
  simpa [P, δ, ENNReal.toReal_ofReal hp] using h

private theorem rareAxisLaw_mean (f : X → E d) (r : Fin k → Bool → X) (o : X)
    (p : ℝ) (hp : 0 ≤ p) (hkp : (k : ℝ) * p ≤ 1) (u : Fin k → Bool) :
    (∫ x, f x ∂(rareAxisLaw r o p hp hkp u : Measure X)) =
      (1 - (k : ℝ) * p) • f o + ∑ i, p • f (r i (u i)) := by
  change (∫ x, f x ∂(ENNReal.ofReal (1 - (k : ℝ) * p) • Measure.dirac o +
    ∑ j, ENNReal.ofReal p • Measure.dirac (r j (u j)))) = _
  have hI (x : X) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hI _ _) (integrable_finsetSum_measure.2 (fun i _ => hI _ _)),
    integral_finsetSum_measure (fun i _ => hI _ _)]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hkp)]


/-- Rare record pairs with orthogonal mean differences yield a vector lower
bound. Each coordinate is tested with the actual population laws differing
only in that pair. The hypotheses use the effective budget for bounded means. -/
theorem vectorMeanMinimaxRisk_orthogonalRareAxis_lower
    (f : X → E d) (r : Fin k → Bool → X) (o : X) (u : Fin k → E d) (hu : Orthonormal ℝ u)
    {α p ε δ : ℝ} (hp : 0 ≤ p) (hkp : (k : ℝ) * p ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (haxis : ∀ j, f (r j true) - f (r j false) = (2 * α) • u j)
    (hpriv : vectorMeanPrivacyScale n ε δ * p ≤ 1 / 2) :
    ENNReal.ofReal ((k : ℝ) * (p * α) ^ 2 / 4) ≤ vectorMeanMinimaxRisk f n ε δ := by
  classical
  unfold vectorMeanMinimaxRisk approxDPMinimaxRisk
  refine le_iInf fun M => ?_
  let I := Fin k → Bool
  let P : I → ProbabilityMeasure X := rareAxisLaw r o p hp hkp
  let m (v : ProbabilityMeasure X) := ∫ x, f x ∂(v : Measure X)
  let Q (ξ : I) := iidOutputLaw M.val (P ξ : Measure X)
  let R := worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X)) m
    M.val (ContinuousLinearMap.id ℝ (E d)) Set.univ
  let g := fun j (z : E d) => ⟪u j, z⟫
  have hg (j : Fin k) : Measurable (g j) := by dsimp [g]; fun_prop
  let t := fun j ξ => g j (m (P ξ))
  let L := fun j ξ => ∫⁻ z, metricSquaredLoss (t j ξ) (g j z) ∂Q ξ
  let F := ENNReal.ofReal ((p * α) ^ 2 / 2)
  have hTV (i : Fin k) (ξ : I) : probabilityTV (Q ξ) (Q (rareAxisFlip i ξ)) ≤ 1 / 2 := by
    refine (probabilityTV_iidLaw_bind_approxDP_le (P ξ : Measure X)
      (P (rareAxisFlip i ξ) : Measure X) M.val M.property hε hδ).trans ?_
    have htv := rareAxisLaw_tv r o p hp hkp ξ i
    have hTv := mul_le_mul_right htv ((n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ))
    refine hTv.trans ?_
    have hκ : 0 ≤ Real.exp ε - 1 + δ := by linarith [Real.one_le_exp hε]
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hκ)]
    have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [← hh]
    exact ENNReal.ofReal_le_ofReal hpriv
  have hdiff (i : Fin k) (ξ : I) :
      dist (t i ξ) (t i (rareAxisFlip i ξ)) ^ 2 = (2 * p * α) ^ 2 := by
    have hm : m (P ξ) - m (P (rareAxisFlip i ξ)) =
        p • (f (r i (ξ i)) - f (r i (!ξ i))) := by
      simp only [m, P, rareAxisLaw_mean, add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · rw [← smul_sub, rareAxisFlip_apply_eq]
      · intro j hj hji
        rw [rareAxisFlip_apply_ne hji, sub_self]
      · simp
    have hnorm : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu.norm_eq_one, one_pow]
    simp only [Real.dist_eq, sq_abs, t, g, ← inner_sub_right]
    rw [hm, real_inner_smul_right]
    cases hξ : ξ i
    · simp only [Bool.not_false]
      rw [show f (r i false) - f (r i true) = -(f (r i true) - f (r i false)) by abel,
        haxis, inner_neg_right, real_inner_smul_right, hnorm]
      ring
    · simp only [Bool.not_true]
      rw [haxis, real_inner_smul_right, hnorm]
      ring
  have hPair (i : Fin k) (ξ : I) : F ≤ L i ξ + L i (rareAxisFlip i ξ) := by
    let η := rareAxisFlip i ξ
    have h₁ : IsProbabilityMeasure ((Q ξ).map (g i)) :=
      (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
    have h₂ : IsProbabilityMeasure ((Q η).map (g i)) :=
      (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
    have h := metricSquaredLoss_pair_lower_of_probabilityTV_le ((Q ξ).map (g i)) ((Q η).map (g i))
      (t i ξ) (t i η) ((probabilityTV_map_le _ _ _ (hg i)).trans (hTV i ξ))
    rw [lintegral_map (measurable_metricSquaredLoss _) (hg i),
      lintegral_map (measurable_metricSquaredLoss _) (hg i), hdiff] at h
    have hhalf : (1 - 1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [hhalf, ← ENNReal.ofReal_mul (by positivity)] at h
    convert h using 2
    ring
  have hLsum (ξ : I) : ∑ j, L j ξ ≤ R := by
    have hLm (j : Fin k) : Measurable (fun z : E d => metricSquaredLoss (t j ξ) (g j z)) :=
      (measurable_metricSquaredLoss _).comp (hg j)
    change (∑ j, ∫⁻ z, metricSquaredLoss (t j ξ) (g j z) ∂Q ξ) ≤ R
    rw [← lintegral_finsetSum _ (fun j _ => hLm j)]
    refine (lintegral_mono (g := metricSquaredLoss (m (P ξ))) ?_).trans ?_
    · intro z
      simp only [metricSquaredLoss, t, g, ← inner_sub_right, dist_eq_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h := hu.sum_inner_products_le (s := Finset.univ) (z - m (P ξ))
      simpa only [Real.norm_eq_abs, sq_abs] using h
    · change (∫⁻ z, metricSquaredLoss (m (P ξ)) z ∂iidOutputLaw M.val (P ξ : Measure X)) ≤ R
      rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)]
      have h := le_worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X)) m
        M.val (ContinuousLinearMap.id ℝ (E d)) Set.univ (P ξ) (Set.mem_univ _)
      unfold iidQuadraticRisk quadraticRisk at h
      have he : metricSquaredLoss (m (P ξ)) =
          quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (m (P ξ)) := by
        funext z
        simp [metricSquaredLoss, dist_eq_norm, quadraticLoss]
      rw [he]
      exact h
  let c : ℝ≥0∞ := (Fintype.card I : ℕ)
  have hc₀ : c ≠ 0 := by dsimp [c]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I).ne'
  have hc_top : c ≠ ⊤ := ENNReal.natCast_ne_top _
  have hOne (j : Fin k) : c * F ≤ 2 * ∑ ξ : I, L j ξ := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun ξ _ => hPair j ξ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at h
    let e : I ≃ I := (rareAxisFlip_involutive j).toPerm
    rw [show (∑ ξ : I, L j (rareAxisFlip j ξ)) = ∑ ξ : I, L j ξ from e.sum_comp (L j),
      ← two_mul] at h
    exact h
  have hAll : c * ((k : ℝ≥0∞) * F) ≤ c * (2 * R) := calc
    _ = ∑ _ : Fin k, c * F := by simp [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    _ ≤ ∑ j, 2 * ∑ ξ : I, L j ξ := Finset.sum_le_sum (fun j _ => hOne j)
    _ = 2 * ∑ ξ : I, ∑ j, L j ξ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _ : I, R := mul_le_mul_right (Finset.sum_le_sum fun ξ _ => hLsum ξ) _
    _ = c * (2 * R) := by simp [c, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  have h := (ENNReal.mul_le_mul_iff_right hc₀ hc_top).mp hAll
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  refine le_trans ?_ h
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring


/-- Coordinate antipodes on the full unit ball give the orthogonal packing,
with any number of selected axes. -/
theorem vectorBallMinimaxRisk_orthogonalRareAxis_lower (d n k : ℕ) (hkd : k ≤ d)
    {p ε δ : ℝ} (hp : 0 ≤ p) (hkp : (k : ℝ) * p ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hpriv : vectorMeanPrivacyScale n ε δ * p ≤ 1 / 2) :
    ENNReal.ofReal ((k : ℝ) * p ^ 2 / 4) ≤ vectorBallMinimaxRisk d n ε δ := by
  let u : Fin k → E d := fun j => EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hkd j)
  have hu : Orthonormal ℝ u :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp _ (Fin.castLE_injective hkd)
  let o : VectorBallRecord d := ⟨0, by simp⟩
  let r (j : Fin k) (b : Bool) : VectorBallRecord d :=
    ⟨if b then u j else -u j, by cases b <;> simp [hu.norm_eq_one]⟩
  have haxis (j : Fin k) : (r j true).val - (r j false).val = (2 * (1 : ℝ)) • u j := by
    simp [r, two_smul]
  simpa only [mul_one, vectorBallMinimaxRisk] using
    vectorMeanMinimaxRisk_orthogonalRareAxis_lower (n := n)
      (fun x : VectorBallRecord d => x.val) r o u hu hp hkp hε hδ haxis hpriv

/-- A numerical choice of axis count and mass for the additive vector rate. -/
theorem orthogonalRareAxis_budget (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ k : ℕ, k ≤ d ∧ ∃ p : ℝ, 0 ≤ p ∧ (k : ℝ) * p ≤ 1 ∧ L * p ≤ 1 / 2 ∧
      min (d : ℝ) (max 1 L) / (16 * max 1 L ^ 2) ≤ (k : ℝ) * p ^ 2 / 4 := by
  let k := min d ⌈L⌉₊
  let q := max (1 : ℝ) L
  let p := 1 / (2 * q)
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  have hLq : L ≤ q := le_max_right _ _
  have h1q : 1 ≤ q := le_max_left _ _
  have hkk : (k : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast min_le_right d ⌈L⌉₊
  have hkq : (k : ℝ) ≤ 2 * q := by linarith [Nat.ceil_lt_add_one hL.le]
  have hqk : min (d : ℝ) q ≤ k := by
    change min (d : ℝ) q ≤ ((min d ⌈L⌉₊ : ℕ) : ℝ)
    rw [Nat.cast_min]
    apply min_le_min le_rfl
    apply max_le
    · exact_mod_cast (Nat.one_le_ceil_iff.mpr hL)
    · exact Nat.le_ceil L
  refine ⟨k, min_le_left _ _, p, by dsimp [p]; positivity, ?_, ?_, ?_⟩
  · change (k : ℝ) * (1 / (2 * q)) ≤ 1
    rw [mul_one_div, div_le_one₀ (by positivity)]
    exact hkq
  · change L * (1 / (2 * q)) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  · change min (d : ℝ) q / (16 * q ^ 2) ≤ (k : ℝ) * (1 / (2 * q)) ^ 2 / 4
    have he : (k : ℝ) * (1 / (2 * q)) ^ 2 / 4 = (k : ℝ) / (16 * q ^ 2) := by
      field_simp
      ring
    rw [he]
    exact div_le_div_of_nonneg_right hqk (by positivity)

/-- On the unit ball the orthogonal lower bound gives the additive privacy
term at every positive effective budget. -/
theorem vectorBallMinimaxRisk_additivePrivacy_lower (d n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let q := max 1 (vectorMeanPrivacyScale n ε δ)
    ENNReal.ofReal (min (d : ℝ) q / (16 * q ^ 2)) ≤ vectorBallMinimaxRisk d n ε δ := by
  obtain ⟨k, hkd, p, hp, hkp, hpriv, hrate⟩ := orthogonalRareAxis_budget d hL
  exact (ENNReal.ofReal_le_ofReal hrate).trans
    (vectorBallMinimaxRisk_orthogonalRareAxis_lower d n k hkd hp hkp hε hδ hpriv)

/-- The exact-order additive privacy term, including the diameter cap. -/
theorem vectorBallMinimaxRisk_additivePrivacyRate_lower (d n : ℕ) (hd : 0 < d) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let L := vectorMeanPrivacyScale n ε δ
    ENNReal.ofReal (min 1 (1 / L * min 1 ((d : ℝ) / L)) / 16) ≤
      vectorBallMinimaxRisk d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  have h := vectorBallMinimaxRisk_additivePrivacy_lower d n hε hδ hL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  change ENNReal.ofReal (min 1 (1 / L * min 1 ((d : ℝ) / L)) / 16) ≤ _
  change ENNReal.ofReal (min (d : ℝ) (max 1 L) / (16 * max 1 L ^ 2)) ≤ _ at h
  refine le_trans ?_ h
  apply ENNReal.ofReal_le_ofReal
  by_cases hL1 : L ≤ 1
  · have hLd : L ≤ d := hL1.trans hd1
    rw [max_eq_left hL1, min_eq_right hd1, min_eq_left ((one_le_div hL).2 hLd), mul_one,
      min_eq_left ((one_le_div hL).2 hL1)]
    norm_num
  · have h1L : 1 ≤ L := le_of_not_ge hL1
    have hLe : 1 / L ≤ 1 := (div_le_one hL).2 h1L
    have hmin : 1 / L * min 1 ((d : ℝ) / L) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
      simpa using hLe
    rw [max_eq_right h1L, min_eq_right hmin]
    rw [show min (d : ℝ) L = L * min 1 (d / L) by
      rw [mul_min_of_nonneg _ _ hL.le, mul_one, mul_div_cancel₀ _ hL.ne', min_comm]]
    apply le_of_eq
    field_simp

/-- Lower half of the unit-ball additive vector rate, with no smaller
privately achievable rate even when epsilon also contributes to the budget. -/
theorem vectorBallMinimaxRisk_additiveRate_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL : 0 < vectorMeanPrivacyScale n ε δ) :
    let L := vectorMeanPrivacyScale n ε δ
    ENNReal.ofReal (min 1 (1 / (n : ℝ) + 1 / L * min 1 ((d : ℝ) / L)) / 128) ≤
      vectorBallMinimaxRisk d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  let s := 1 / (n : ℝ)
  let a := 1 / L * min 1 ((d : ℝ) / L)
  have hs := vectorBallMinimaxRisk_sampling_lower d n hd hn ε δ
  have ha := vectorBallMinimaxRisk_additivePrivacyRate_lower d n hd hε hδ hL
  have hsR : ENNReal.ofReal (s / 64) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ hs
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp [s]
    ring
  have haR : ENNReal.ofReal (min 1 a / 64) ≤ vectorBallMinimaxRisk d n ε δ := by
    refine le_trans ?_ ha
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ a := by dsimp [a]; positivity
    linarith [le_min zero_le_one this]
  change ENNReal.ofReal (min 1 (s + a) / 128) ≤ _
  apply le_trans _ (max_le hsR haR)
  rw [← ENNReal.ofReal_max]
  apply ENNReal.ofReal_le_ofReal
  have hmax₁ := le_max_left (s / 64) (min 1 a / 64)
  have hmax₂ := le_max_right (s / 64) (min 1 a / 64)
  have ht : min 1 (s + a) ≤ s + min 1 a := by
    by_cases h : a ≤ 1
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (by dsimp [s]; positivity))
  linarith

/-- In the overlap of the additive-dominated and high-dimensional regimes,
the unit-ball lower bound has the subsampling rate. In particular it applies
to additive-only privacy. -/
theorem vectorBallMinimaxRisk_highDimAdditive_lower (d n : ℕ) (hd : 0 < d)
    (hn : 0 < n) {ε δ c₀ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₀ : 0 < c₀) (hdim : c₀ * (n : ℝ) ≤ d) (hdominates : Real.exp ε - 1 ≤ δ) :
    ENNReal.ofReal (min 1 (c₀ / 2) * min 1 (((n : ℝ) * δ)⁻¹) / 32) ≤
      vectorBallMinimaxRisk d n ε δ := by
  let L := vectorMeanPrivacyScale n ε δ
  let t := (n : ℝ) * δ
  let a := min 1 (c₀ / 2)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hκ : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hL : 0 < L := mul_pos hnR (by linarith)
  have ht : 0 < t := mul_pos hnR hδ
  have htL : L ≤ 2 * t := by
    dsimp [L, vectorMeanPrivacyScale, t]
    linarith [mul_le_mul_of_nonneg_left hdominates hnR.le]
  have htN : t ≤ n := by
    simpa [t] using mul_le_mul_of_nonneg_left hδ1 hnR.le
  have hLa : c₀ / 2 ≤ (d : ℝ) / L := by
    rw [le_div_iff₀ hL]
    have h := mul_le_mul_of_nonneg_left (htL.trans (mul_le_mul_of_nonneg_left htN (by norm_num)))
      (show 0 ≤ c₀ / 2 by positivity)
    nlinarith
  have ha0 : 0 ≤ a := le_min zero_le_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hcompare : a / 2 * min 1 t⁻¹ ≤ min 1 (1 / L * min 1 ((d : ℝ) / L)) := by
    refine le_min ?_ ?_
    · calc
        _ ≤ a / 2 * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 := by linarith
    · calc
        _ ≤ a / 2 * t⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (1 / (2 * t)) * a := by ring
        _ ≤ _ := mul_le_mul (one_div_le_one_div_of_le hL htL) (min_le_min le_rfl hLa) ha0
          (by positivity)
  have h := vectorBallMinimaxRisk_additivePrivacyRate_lower d n hd hε hδ.le hL
  refine le_trans ?_ h
  apply ENNReal.ofReal_le_ofReal
  change a * min 1 t⁻¹ / 32 ≤ min 1 (1 / L * min 1 ((d : ℝ) / L)) / 16
  have h' := div_le_div_of_nonneg_right hcompare (by norm_num : (0 : ℝ) ≤ 16)
  linarith

end FormalDP
