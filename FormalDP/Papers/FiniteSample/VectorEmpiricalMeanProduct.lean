import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanRate
import FormalDP.Papers.FiniteSample.VectorProductSignSampling

/-! Independent-coordinate witnesses for the empirical-mean-only lower bound. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem false_fill_law_product {d : ℕ} (i : Fin d) (P : ProbabilityMeasure Bool) :
    let μ : Fin d → ProbabilityMeasure Bool :=
      Function.update (fun _ => ⟨Measure.dirac false, inferInstance⟩) i P
    (P : Measure Bool).map (fun b : Bool => Function.update (fun _ : Fin d => false) i b) =
      Measure.pi (fun j => (μ j : Measure Bool)) := by
  classical
  dsimp only
  let v : Fin d → Bool := fun _ => false
  let Q : Measure (Fin d → Bool) := Measure.pi (fun _ => Measure.dirac false)
  have hQ : Q = Measure.dirac v := by
    apply Measure.ext_of_singleton
    intro x
    have he : Q {x} = ∏ j : Fin d, (Measure.dirac false : Measure Bool) {x j} :=
      Measure.pi_singleton _ _
    rw [he]
    by_cases hx : x = v
    · subst x
      simp [v]
    · have hne : ∃ j, x j ≠ false := by
        by_contra! h
        exact hx (funext h)
      obtain ⟨j, hj⟩ := hne
      have hs : (Measure.dirac false : Measure Bool) {x j} = 0 := by
        simp [Ne.symm hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hs, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Ne.symm hx]
  let f (q : (Fin d → Bool) × Bool) := Function.update q.1 i q.2
  have h := pi_update_replace (fun _ : Fin d => Measure.dirac false)
    (P : Measure Bool) i
  change (Q.prod (P : Measure Bool)).map f =
    Measure.pi (Function.update (fun _ : Fin d => Measure.dirac false) i (P : Measure Bool)) at h
  rw [hQ, Measure.dirac_prod, Measure.map_map (measurable_of_finite f) (measurable_of_finite _)] at h
  change _ = Measure.pi (fun j => ((Function.update (fun _ : Fin d =>
    (⟨Measure.dirac false, inferInstance⟩ : ProbabilityMeasure Bool)) i P) j : Measure Bool))
  refine h.trans ?_
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    erw [Function.update_self, Function.update_self]
    rfl
  · erw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- The transport lower bound for bounded dimensions can be witnessed by
one Bernoulli coordinate; the other coordinates are deterministic. -/
theorem exists_vectorSign_productRisk_ge_transport {d n : ℕ} (hd : 0 < d)
    (M : Mechanism (VectorSignRecord d) (E d) n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    ∃ P : Fin d → ProbabilityMeasure Bool,
      let Q := Measure.pi (fun j => (P j : Measure Bool))
      ENNReal.ofReal (1 / (128 * max 1 (vectorMeanPrivacyScale n ε δ) ^ 2)) ≤
        mechanismRisk M (iidLaw Q n) (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂Q)) := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let e : E d := EuclideanSpace.single i 1
  let v : Fin d → Bool := fun _ => false
  let u (b : Bool) : VectorSignRecord d := Function.update v i b
  let c : E d := WithLp.toLp 2 (fun j : Fin d => if j = i then 0 else -1)
  let f (b : Bool) : E d := (if b then (1 : ℝ) else -1) • e
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hs (b : Bool) : vectorSignRecordValue (u b) = f b + c := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> cases b <;>
      simp [u, v, c, f, e, hj, vectorSignRecordValue, PiLp.add_apply]
  have hf : f false = -f true := by simp [f]
  have hfn : ‖f true‖ = 1 := by simpa [f] using he
  let F : E d → E d := fun z => z - c
  have hF : Measurable F := by dsimp [F]; fun_prop
  let N := (M.mapRecords u (measurable_of_finite u)).postprocess F hF
  have hN : IsApproxDP N ε δ :=
    (M.mapRecords_isApproxDP u (measurable_of_finite u) hε hδ hM).postprocess _ F hF
  let B := max 1 (vectorMeanPrivacyScale n ε δ)
  let w := ENNReal.ofReal (1 / (128 * B ^ 2))
  have hraw := vectorMeanMinimaxRisk_transport_lower f true false hf n hε hδ
  rw [hfn, one_pow] at hraw
  unfold vectorMeanMinimaxRisk at hraw
  have hNbound := approxDPMinimaxRisk_le
    (fun P : ProbabilityMeasure Bool => (P : Measure Bool))
    (fun P => ∫ b, f b ∂(P : Measure Bool)) N hN
    (ContinuousLinearMap.id ℝ (E d)) Set.univ
  have hlt : w < ENNReal.ofReal (1 / (64 * B ^ 2)) := by
    dsimp only [w]
    apply ENNReal.ofReal_lt_ofReal_iff (by have : 0 < B := zero_lt_one.trans_le (le_max_left _ _); positivity) |>.mpr
    have : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos this])
  have h := hlt.trans_le (hraw.trans hNbound)
  rw [worstCaseQuadraticRisk] at h
  obtain ⟨P, hP⟩ := lt_iSup_iff.mp h
  let Q : Measure (VectorSignRecord d) := (P.val : Measure Bool).map u
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite u).aemeasurable).mpr inferInstance
  let W := ContinuousLinearMap.id ℝ (E d)
  have htarget : (∫ x, vectorSignRecordValue x ∂Q) =
      (∫ b, f b ∂(P.val : Measure Bool)) + c := by
    rw [show Q = (P.val : Measure Bool).map u from rfl,
      integral_map (measurable_of_finite u).aemeasurable
        (measurable_of_finite vectorSignRecordValue).aestronglyMeasurable]
    simp_rw [hs]
    rw [integral_add Integrable.of_finite (integrable_const _)]
    rw [integral_const, probReal_univ, one_smul]
  have hloss (z : E d) : (1 : ℝ≥0∞) * quadraticLoss W
      (∫ b, f b ∂(P.val : Measure Bool)) (F z) ≤
        quadraticLoss W (∫ x, vectorSignRecordValue x ∂Q) z := by
    rw [htarget]
    have heq : z - c - (∫ b, f b ∂(P.val : Measure Bool)) =
      z - ((∫ b, f b ∂(P.val : Measure Bool)) + c) := by abel
    simp only [F, W, quadraticLoss, one_mul, ContinuousLinearMap.id_apply, heq, le_rfl]
  have hr := quadraticRisk_mapRecords_postprocess_le M (P.val : Measure Bool) u
    (measurable_of_finite u) F hF W W (∫ b, f b ∂(P.val : Measure Bool))
    (∫ x, vectorSignRecordValue x ∂Q) 1 hloss
  have hP' := hP.le.trans (by simpa [iidQuadraticRisk, N, one_mul] using hr)
  let R : Fin d → ProbabilityMeasure Bool :=
    Function.update (fun _ => ⟨Measure.dirac false, inferInstance⟩) i P.val
  have hQ : Q = Measure.pi (fun j => (R j : Measure Bool)) := false_fill_law_product i P.val
  refine ⟨R, ?_⟩
  change w ≤ _
  rw [← hQ]
  change w ≤ quadraticRisk M (iidLaw Q n) W (∫ x, vectorSignRecordValue x ∂Q) at hP'
  unfold quadraticRisk at hP'
  rwa [show quadraticLoss W (∫ x, vectorSignRecordValue x ∂Q) =
    metricSquaredLoss (∫ x, vectorSignRecordValue x ∂Q) by
      funext z
      simp [W, quadraticLoss, metricSquaredLoss, dist_eq_norm]] at hP'

/-- The sign-row model has independent Bernoulli coordinates, represented
explicitly as a product of probability measures. -/
theorem vectorScoreRowLaw_product {d : ℕ} (θ : Fin d → ℝ) :
    ∃ P : Fin d → ProbabilityMeasure Bool, vectorScoreRowLaw θ = Measure.pi fun j => (P j : Measure Bool) := by
  unfold vectorScoreRowLaw
  refine ⟨fun j => ⟨_, ?_⟩, rfl⟩
  infer_instance

/-- The full capped logarithmic privacy cost of an empirical-mean-only
release occurs already at product sign populations, in every dimension. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_privacy {δbar : ℝ}
    (hδbar : 0 ≤ δbar) (hδbar1 : δbar < 1) :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δbar → 0 < vectorMeanPrivacyScale n ε δ →
      ∀ (M : Mechanism (VectorSignRecord d) (E d) n), IsApproxDP M ε δ →
        IsVectorEmpiricalMeanRelease vectorSignRecordValue M →
      ∃ P : Fin d → ProbabilityMeasure Bool,
        let Q := Measure.pi (fun j => (P j : Measure Bool))
        ENNReal.ofReal (c * d * min 1
          ((d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)) ≤
          mechanismRisk M (iidLaw Q n) (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂Q)) := by
  obtain ⟨D, hD, C, hC, hpack⟩ := exists_empiricalMeanPacking_parameters hδbar hδbar1
  let c := min C (1 / (128 * (D : ℝ) ^ 3))
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ : 0 < (D : ℝ) := zero_lt_one.trans_le hD₁
  have hc : 0 < c := lt_min hC (by positivity)
  refine ⟨c, hc, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδmax hL M hM hMe
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let t := (d : ℝ) * J / L ^ 2
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hJ₁ : 0 ≤ J := by
    unfold J vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have hJd : J ≤ d := by
    unfold J vectorMeanPrivacyLog
    split_ifs <;> first | exact le_rfl | exact min_le_left _ _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  by_cases hdim : D ≤ d
  · obtain ⟨k, B, h, hk, hB, hh, hsize, hcap, hscale, hbudget⟩ :=
      hpack d n hdim hn ε δ hε hε1 hδ hδmax hL
    obtain ⟨θ, hθ, hR⟩ := exists_vectorEmpiricalMean_productRisk_ge_of_packing
      d n k B hd hn hk hB hsize hh hcap hε hδ hbudget M hM hMe
    obtain ⟨P, hP⟩ := vectorScoreRowLaw_product θ
    refine ⟨P, ?_⟩
    dsimp only
    rw [← hP, vectorScoreRowLaw_mean θ (fun i => (hθ i).trans (by norm_num))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR
    have hx : c * min 1 t ≤ C * min 1 t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min zero_le_one ht)
    have hy := mul_le_mul_of_nonneg_left (hx.trans hscale) hdR.le
    change c * (d : ℝ) * min 1 t ≤ (d : ℝ) * h ^ 2 * (k : ℝ) * ((1 - δbar) / 2) / 192
    nlinarith only [hy]
  · obtain ⟨P, hP⟩ := exists_vectorSign_productRisk_ge_transport hd M hε hδ hM
    refine ⟨P, (ENNReal.ofReal_le_ofReal ?_).trans hP⟩
    change c * (d : ℝ) * min 1 t ≤ 1 / (128 * max 1 L ^ 2)
    have hB := min_le_right C (1 / (128 * (D : ℝ) ^ 3))
    have hdd : (d : ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hdim)
    have hD₂ : (1 : ℝ) ≤ (D : ℝ)^2 := by
      simpa using (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) hD₀.le).2 hD₁
    have hcd : c * (d : ℝ) ≤ 1 / (128 * (D : ℝ) ^ 2) := calc
      _ ≤ (1 / (128 * (D : ℝ) ^ 3)) * (D : ℝ) :=
        mul_le_mul hB hdd hdR.le (by positivity)
      _ = _ := by field_simp
    rcases le_total L 1 with hLe | hLe
    · rw [max_eq_left hLe, one_pow, mul_one]
      calc
        _ ≤ c * (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 / (128 * (D : ℝ) ^ 2) := by simpa only [mul_one] using hcd
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [max_eq_right hLe]
    have hDJ : (d : ℝ) * J ≤ (D : ℝ) ^ 2 := by
      simpa only [pow_two] using mul_le_mul hdd (hJd.trans hdd) hJ₁ hD₀.le
    have htD : t ≤ (D : ℝ) ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_right hDJ (sq_nonneg _)
    calc
      _ ≤ (1 / (128 * (D : ℝ)^2)) * ((D : ℝ)^2 / L^2) :=
        mul_le_mul hcd ((min_le_right _ _).trans htD)
          (le_min zero_le_one ht) (by positivity)
      _ = _ := by field_simp

/-- The sign-cube lower bound for empirical-mean releases
is witnessed on independent-coordinate populations. The witness may
depend on the chosen release but the lower constant depends only on δ̄. -/
theorem exists_vectorEmpiricalMean_productRisk_ge_logRate {δbar : ℝ}
    (hδbar : 0 ≤ δbar) (hδbar1 : δbar < 1) :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δbar → 0 < vectorMeanPrivacyScale n ε δ →
      ∀ (M : Mechanism (VectorSignRecord d) (E d) n), IsApproxDP M ε δ →
        IsVectorEmpiricalMeanRelease vectorSignRecordValue M →
      ∃ P : Fin d → ProbabilityMeasure Bool,
        let Q := Measure.pi (fun j => (P j : Measure Bool))
        ENNReal.ofReal (c * d * min 1 (1 / (n : ℝ) +
          (d : ℝ) * vectorMeanPrivacyLog d ε δ / vectorMeanPrivacyScale n ε δ ^ 2)) ≤
          mechanismRisk M (iidLaw Q n) (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂Q)) := by
  obtain ⟨C, hC, hpriv⟩ := exists_vectorEmpiricalMean_productRisk_ge_privacy hδbar hδbar1
  let c₀ := min C (1 / 64)
  let c := c₀ / 2
  have hc₀ : 0 < c₀ := lt_min hC (by norm_num)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro d n hd hn ε δ hε hε1 hδ hδmax hL M hM hMe
  let L := vectorMeanPrivacyScale n ε δ
  let J := vectorMeanPrivacyLog d ε δ
  let t := (d : ℝ) * J / L ^ 2
  let s := 1 / (n : ℝ)
  let a := min 1 (s + t)
  have hJ₁ : 0 ≤ J := by
    unfold J vectorMeanPrivacyLog
    split_ifs
    · positivity
    · exact le_min (by positivity) (by unfold relativeGaussianLog; positivity)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ha : a ≤ s + min 1 t := by
    rcases le_total t 1 with ht1 | ht1
    · dsimp [a]; rw [min_eq_right ht1]; exact min_le_right _ _
    · dsimp [a]; rw [min_eq_left ht1]; linarith [min_le_left (1 : ℝ) (s + t)]
  rcases le_total (min 1 t) s with hS | hP
  · obtain ⟨θ, _, h⟩ := vectorSignProductSampling_lower hn M
    obtain ⟨P, hLaw⟩ := vectorScoreRowLaw_product θ
    refine ⟨P, (ENNReal.ofReal_le_ofReal ?_).trans (by simpa only [← hLaw] using h)⟩
    change c * (d : ℝ) * a ≤ (d : ℝ) / (64 * n)
    calc
      _ ≤ c * (d : ℝ) * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha, hS]) (by positivity)
      _ = c₀ * (d : ℝ) * s := by dsimp [c]; ring
      _ ≤ (1 / 64 : ℝ) * ((d : ℝ) * s) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by dsimp [s]; ring
  · obtain ⟨P, h⟩ := hpriv d n hd hn ε δ hε hε1 hδ hδmax hL M hM hMe
    refine ⟨P, (ENNReal.ofReal_le_ofReal ?_).trans h⟩
    change c * (d : ℝ) * a ≤ C * (d : ℝ) * min 1 t
    calc
      _ ≤ c * (d : ℝ) * (2 * min 1 t) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha, hP]) (by positivity)
      _ = c₀ * (d : ℝ) * min 1 t := by dsimp [c]; ring
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc C]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

end FormalDP
