import FormalDP.Papers.FiniteSample.VectorHighDimRate
import FormalDP.Papers.FiniteSample.VectorTypeRate
import FormalDP.Papers.FiniteSample.VectorEmpiricalMeanGap

/-! Product-population comparisons at two budget sequences
for empirical-mean and unrestricted releases. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

/-- Upper and lower bounds for independent sign coordinates on the first
transition sequence. The mechanism still has full record-level privacy. -/
theorem vectorSignProductMinimaxRisk_transitionSequence_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1 / 3) : ℝ) →
      δ = (n : ℝ) ^ (-(2 / 3) : ℝ) / Real.sqrt (Real.log n) →
      let b := (n : ℝ) ^ (2 / 3 : ℝ)
      ENNReal.ofReal (b / 86400) ≤ vectorSignProductMinimaxRisk n n ε δ ∧
        vectorSignProductMinimaxRisk n n ε δ ≤
          ENNReal.ofReal (2 * (b * Real.sqrt (Real.log n))) := by
  obtain ⟨_, _, hupper⟩ := vectorMinimaxRisk_transitionSequence
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hupper, vectorTwoLevelScore_transitionSequence_calibration 0 0,
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with n hupper hcal hlog ε δ ha hδ
  obtain ⟨hn, hcal⟩ := hcal
  obtain ⟨hε, _, hδ₀, _, _, _, _, _, _⟩ := hcal ha hδ
  let x : ℝ := n
  let b := x ^ (2 / 3 : ℝ)
  change ENNReal.ofReal (b / 86400) ≤ vectorSignProductMinimaxRisk n n ε δ ∧
    vectorSignProductMinimaxRisk n n ε δ ≤
      ENNReal.ofReal (2 * (b * Real.sqrt (Real.log x)))
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hb : 0 < b := Real.rpow_pos_of_pos hx _
  have hroot : 1 ≤ Real.sqrt (Real.log x) := by
    simpa using Real.sqrt_le_sqrt hlog
  have hneg : x ^ (-(2 / 3) : ℝ) = b⁻¹ := Real.rpow_neg hx.le _
  have hδle : δ ≤ b⁻¹ := by
    rw [hδ, hneg]
    exact div_le_self (inv_nonneg.mpr hb.le) hroot
  have hA : x * (Real.exp ε - 1) = b := by
    rw [ha]
    change x * x ^ (-(1 / 3) : ℝ) = b
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  have hxb : x ≤ b ^ 2 := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = b ^ 2 := by
        dsimp [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
  have hxb' : x ^ 2 = b ^ 3 := by
    dsimp [b]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 2]
    norm_num
  have hD : x * δ * (x + x) ≤ 2 * b ^ 2 := calc
    _ ≤ x * b⁻¹ * (x + x) := by gcongr
    _ = 2 * (x ^ 2 * b⁻¹) := by ring
    _ = 2 * b ^ 2 := by
      rw [hxb']
      field_simp
  have hden : 0 < b ^ 2 + x * δ * (x + x) := by positivity
  have hinc : x / (3 * b ^ 2) ≤ min 1 (x / (b ^ 2 + x * δ * (x + x))) := by
    refine le_min ((div_le_one₀ (by positivity)).2 ?_) ?_
    · linarith [sq_nonneg b]
    · exact div_le_div_of_nonneg_left hx.le hden (by linarith)
  have hscore := vectorSignProductMinimaxRisk_independentScore_lower n n hn hn hε.le hδ₀
  change ENNReal.ofReal (x * min 1 (x /
    ((x * (Real.exp ε - 1)) ^ 2 + x * δ * (x + x))) / (288 * (10 : ℝ) ^ 2)) ≤ _ at hscore
  rw [hA] at hscore
  refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans hscore,
    (vectorSignProductMinimaxRisk_le_sign n n ε δ).trans (hupper ha hδ).2.1⟩
  calc
    b / 86400 = x * (x / (3 * b ^ 2)) / (288 * (10 : ℝ) ^ 2) := by
      rw [show x * (x / (3 * b ^ 2)) = x ^ 2 / (3 * b ^ 2) by ring, hxb']
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinc hx.le) (by norm_num)

/-- Empirical-mean-only minimax risk over independent sign coordinates.
Privacy and the restriction on the release apply to every sign database. -/
def vectorSignProductEmpiricalMeanMinimaxRisk (d n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  constrainedMinimaxRisk (fun P : ProbabilityMeasure (VectorSignRecord d) =>
    (P : Measure (VectorSignRecord d)))
    (fun P => ∫ x, vectorSignRecordValue x ∂(P : Measure _)) n
    (fun M => IsApproxDP M ε δ ∧ IsVectorEmpiricalMeanRelease vectorSignRecordValue M)
    (ContinuousLinearMap.id ℝ (E d))
    {p | ∃ t : Fin d → ℝ, (p : Measure _) = vectorScoreRowLaw t}

private theorem vectorScoreRowLaw_of_product {d : ℕ} (P : Fin d → ProbabilityMeasure Bool) :
    ∃ t : Fin d → ℝ, vectorScoreRowLaw t = Measure.pi (fun j => (P j : Measure Bool)) := by
  let p (j : Fin d) : ℝ := (P j : Measure Bool).real {true}
  let t := fun j => 2 * p j - 1
  have ht (j : Fin d) : |t j| ≤ 1 := by
    apply abs_le.mpr
    have hlo : 0 ≤ p j := measureReal_nonneg
    have hhi : p j ≤ 1 := measureReal_le_one
    constructor <;> dsimp only [t] <;> linarith
  refine ⟨t, ?_⟩
  rw [vectorScoreRowLaw_eq_bernoulliPi t ht]
  congr 1
  funext j
  have htrue : bernoulliSignLaw (t j) (ht j) {true} = (P j : Measure Bool) {true} := by
    rw [bernoulliSignLaw,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    change ENNReal.ofReal ((1 + t j) / 2) = (P j : Measure Bool) {true}
    rw [show (1 + t j) / 2 = p j by dsimp [t]; ring]
    exact ofReal_measureReal (measure_ne_top _ _)
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have hc : ({true} : Set Bool)ᶜ = {false} := by
      ext b
      cases b <;> simp
    rw [← hc, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), htrue]
  · exact htrue

private theorem vectorSignProductEmpiricalMeanMinimaxRisk_sharpRate :
    ∃ c > (0 : ℝ), ∀ d n : ℕ, 0 < d → 0 < n → ∀ ε δ : ℝ,
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → δ < 1 → 0 < vectorMeanPrivacyScale n ε δ →
      let r := vectorEmpiricalMeanSharpRate d n ε δ
      ENNReal.ofReal (c * (d : ℝ) * r) ≤ vectorSignProductEmpiricalMeanMinimaxRisk d n ε δ ∧
        vectorSignProductEmpiricalMeanMinimaxRisk d n ε δ ≤ ENNReal.ofReal (6144 * (d : ℝ) * r) := by
  obtain ⟨c, hc, hwitness⟩ := exists_vectorEmpiricalMean_productRisk_ge_revisedRate
  obtain ⟨_, _, hupper⟩ := vectorEmpiricalMeanMinimaxRisk_sharpRate
  refine ⟨c, hc, fun d n hd hn ε δ hε hε1 hδ hδ1 hscale => ⟨?_, ?_⟩⟩
  · unfold vectorSignProductEmpiricalMeanMinimaxRisk constrainedMinimaxRisk
    refine le_iInf fun W => ?_
    obtain ⟨P, hP⟩ := hwitness d n hd hn ε δ hε hε1 hδ hδ1 hscale
      W.val W.property.1 W.property.2
    let Q : ProbabilityMeasure (VectorSignRecord d) :=
      ⟨Measure.pi (fun j => (P j : Measure Bool)), inferInstance⟩
    obtain ⟨t, ht⟩ := vectorScoreRowLaw_of_product P
    have hr := le_worstCaseQuadraticRisk
      (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure (VectorSignRecord d)))
      (fun P : ProbabilityMeasure (VectorSignRecord d) =>
        ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord d)))
      W.val (ContinuousLinearMap.id ℝ (E d)) {p | ∃ t : Fin d → ℝ, (p : Measure _) = vectorScoreRowLaw t}
      Q ⟨t, ht.symm⟩
    let θ := ∫ x, vectorSignRecordValue x ∂(Q : Measure (VectorSignRecord d))
    change mechanismRisk W.val (iidLaw (Q : Measure (VectorSignRecord d)) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) θ) ≤ _ at hr
    rw [show quadraticLoss (ContinuousLinearMap.id ℝ (E d)) θ =
      metricSquaredLoss θ by funext z; simp [metricSquaredLoss, dist_eq_norm, quadraticLoss]] at hr
    exact hP.trans hr
  · apply le_trans _ (hupper d n hd hn ε δ hε hε1 hδ hδ1 hscale).1.2
    unfold vectorSignProductEmpiricalMeanMinimaxRisk vectorEmpiricalMeanMinimaxRisk
    exact constrainedMinimaxRisk_mono_set _ _ n _ _ (subset_univ _)

private theorem vectorEmpiricalMeanSharpRate_sqrtSample_calibration :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1 / 3) : ℝ) →
      δ = (n : ℝ) ^ (-(1 / 2) : ℝ) →
      let b := (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)
      let g := (n : ℝ) * vectorEmpiricalMeanSharpRate n n ε δ
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < vectorMeanPrivacyScale n ε δ ∧
        b / 48 ≤ g ∧ g ≤ 2 * b := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hg : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ (1 / 3 : ℝ)‖ :=
    ((isLittleO_log_rpow_atTop (r := 1 / 3) (by norm_num)).comp_tendsto hnat).bound
      (by norm_num)
  filter_upwards [hnat.eventually (eventually_ge_atTop (4 : ℝ)),
    hlog.eventually (eventually_ge_atTop (1 : ℝ)), hg] with n hn hlog hg
  have hn₀ : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hn)
  refine ⟨hn₀, fun {ε δ} ha hδ => ?_⟩
  let x : ℝ := n
  let l := Real.log x
  let a := Real.exp ε - 1
  let J := vectorMeanPrivacyLog n ε δ
  let Λ := vectorMeanPrivacyScale n ε δ
  let b := x ^ (2 / 3 : ℝ)
  let q := x ^ (1 / 3 : ℝ)
  change 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < Λ ∧
    b * l / 48 ≤ x * max (1 / x) ((1 - δ) * min 1 (x * J / Λ ^ 2)) ∧
    x * max (1 / x) ((1 - δ) * min 1 (x * J / Λ ^ 2)) ≤ 2 * (b * l)
  have hx : 0 < x := Nat.cast_pos.mpr hn₀
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn₀
  have hq : 0 < q := Real.rpow_pos_of_pos hx _
  have hb : 0 < b := Real.rpow_pos_of_pos hx _
  have hb1 : 1 ≤ b := Real.one_le_rpow hx1 (by norm_num)
  have hl : 1 ≤ l := hlog
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hlq : l ≤ (1 / 2 : ℝ) * q := by
    change ‖l‖ ≤ (1 / 2 : ℝ) * ‖q‖ at hg
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl₀, abs_of_pos hq] using hg
  have hδ₀ : 0 < δ := hδ.symm ▸ Real.rpow_pos_of_pos hx _
  have hδhalf : δ ≤ 1 / 2 := by
    change δ = x ^ (-(1 / 2) : ℝ) at hδ
    rw [hδ, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      norm_num
      exact hn)
  have hδ₁ : δ < 1 := hδhalf.trans_lt (by norm_num)
  have ha₀ : 0 < a := by
    dsimp [a]
    rw [ha]
    exact Real.rpow_pos_of_pos hx _
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [ha]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hε : 0 < ε := Real.one_lt_exp_iff.mp (by dsimp [a] at ha₀; linarith)
  have hε₁ : ε ≤ 1 := Real.exp_le_exp.mp
    (by dsimp [a] at ha1; linarith [Real.add_one_le_exp (1 : ℝ)])
  have hA : x * a = b := by
    change a = x ^ (-(1 / 3) : ℝ) at ha
    rw [ha]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    dsimp [b]
    congr 1
    norm_num
  have hs : x * δ = Real.sqrt x := by
    change δ = x ^ (-(1 / 2) : ℝ) at hδ
    rw [hδ, Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  have hs_le : Real.sqrt x ≤ b := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hΛ : Λ = b + Real.sqrt x := by
    change x * (a + δ) = _
    rw [mul_add, hA, hs]
  have hΛlo : b ≤ Λ := by rw [hΛ]; linarith [Real.sqrt_nonneg x]
  have hΛhi : Λ ≤ 2 * b := by rw [hΛ]; linarith
  have hΛ₀ : 0 < Λ := hb.trans_le hΛlo
  have hlogratio : Real.log (a / δ) = l / 6 := by
    change a = x ^ (-(1 / 3) : ℝ) at ha
    rw [ha, hδ, Real.log_div (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hx _).ne',
      Real.log_rpow hx, Real.log_rpow hx]
    dsimp [l]
    ring
  have hJ : J = min x (1 + l / 6) := by
    dsimp only [J, vectorMeanPrivacyLog, relativeGaussianLog]
    rw [ite_eq_right hδ₀.ne']
    change min x (1 + max 0 (Real.log (a / δ))) = _
    rw [hlogratio, max_eq_right (by positivity)]
  have hJlo : l / 6 ≤ J := by
    rw [hJ]
    refine le_min ?_ (by linarith)
    have h := Real.log_le_self hx.le
    change l ≤ x at h
    linarith
  have hJhi : J ≤ 2 * l := by
    rw [hJ]
    exact (min_le_right _ _).trans (by linarith)
  have hb_sq : b ^ 2 = x * q := by
    dsimp [b,q]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  have hb_cube : b ^ 3 = x ^ 2 := by
    dsimp [b]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 2]
    norm_num
  have hcap : x * J / Λ ^ 2 ≤ 1 := by
    apply (div_le_one₀ (by positivity)).mpr
    calc
      _ ≤ x * (2 * l) := mul_le_mul_of_nonneg_left hJhi hx.le
      _ ≤ x * q := mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ = b ^ 2 := hb_sq.symm
      _ ≤ Λ ^ 2 := (sq_le_sq₀ hb.le hΛ₀.le).mpr hΛlo
  have hnoise_lo : b * l / 24 ≤ x * (x * J / Λ ^ 2) := calc
    _ = x ^ 2 * (l / 6) / (2 * b) ^ 2 := by
      rw [← hb_cube]
      field_simp
      norm_num
    _ ≤ x ^ 2 * J / (2 * b) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJlo (sq_nonneg x)) (sq_nonneg _)
    _ ≤ x ^ 2 * J / Λ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg x) (by linarith))
        (by positivity) ((sq_le_sq₀ hΛ₀.le (by positivity)).mpr hΛhi)
    _ = _ := by ring
  have hnoise_hi : x * (x * J / Λ ^ 2) ≤ 2 * (b * l) := calc
    _ = x ^ 2 * J / Λ ^ 2 := by ring
    _ ≤ x ^ 2 * J / b ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg x) (by linarith))
        (by positivity) ((sq_le_sq₀ hb.le hΛ₀.le).mpr hΛlo)
    _ ≤ x ^ 2 * (2 * l) / b ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJhi (sq_nonneg x)) (sq_nonneg _)
    _ = _ := by
      rw [← hb_cube]
      field_simp
  have hfactor : (1/2 : ℝ) ≤ 1 - δ := by linarith
  have hnoise_nonneg : 0 ≤ x * (x * J / Λ ^ 2) := by
    have : 0 ≤ J := (by positivity : 0 ≤ l / 6).trans hJlo
    positivity
  have hbL : 1 ≤ b * l :=
    (by simpa using mul_le_mul hb1 hl zero_le_one hb.le)
  rw [min_eq_right hcap, mul_max_of_nonneg _ _ hx.le, show x * (1 / x) = 1 by field_simp,
    show x * ((1 - δ) * (x * J / Λ ^ 2)) = (1 - δ) * (x * (x * J / Λ ^ 2)) by ring]
  refine ⟨hε.le, hε₁, hδ₀, hδ₁, hΛ₀, ?_, ?_⟩
  · calc
      _ = (1 / 2 : ℝ) * (b * l / 24) := by ring
      _ ≤ (1 - δ) * (x * (x * J / Λ ^ 2)) :=
        mul_le_mul hfactor hnoise_lo (by positivity) (by linarith)
      _ ≤ _ := le_max_right _ _
  · refine max_le (by linarith) ?_
    exact (mul_le_of_le_one_left hnoise_nonneg (by linarith)).trans hnoise_hi

/-- Along the second budget sequence, the
actual unrestricted risk, empirical-mean risk, and their ratio have orders
N^(1/2), N^(2/3) log N, and N^(1/6) log N, all for independent sign coordinates. -/
theorem vectorSignProductMinimaxRisk_sqrtSample_empiricalMean_comparison :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ε δ : ℝ},
      Real.exp ε - 1 = (n : ℝ) ^ (-(1 / 3) : ℝ) →
      δ = (n : ℝ) ^ (-(1 / 2) : ℝ) →
      let R := vectorSignProductMinimaxRisk n n ε δ
      let M := vectorSignProductEmpiricalMeanMinimaxRisk n n ε δ
      let b := (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)
      let w := (n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)
      (ENNReal.ofReal (Real.sqrt (n : ℝ) / 86400) ≤ R ∧
        R ≤ ENNReal.ofReal (2 * Real.sqrt (n : ℝ))) ∧
      (ENNReal.ofReal (c / 48 * b) ≤ M ∧ M ≤ ENNReal.ofReal (12288 * b)) ∧
      (c / 96 * w ≤ M.toReal / R.toReal ∧ M.toReal / R.toReal ≤ 1061683200 * w) := by
  obtain ⟨c, hc, hM⟩ := vectorSignProductEmpiricalMeanMinimaxRisk_sharpRate
  refine ⟨c, hc, ?_⟩
  filter_upwards [vectorEmpiricalMeanSharpRate_sqrtSample_calibration] with n hcal ε δ ha hδ
  obtain ⟨hn, hcal⟩ := hcal
  obtain ⟨hε, hε₁, hδ₀, hδ₁, hΛ, hlo, hhi⟩ := hcal ha hδ
  let x : ℝ := n
  let R := vectorSignProductMinimaxRisk n n ε δ
  let M := vectorSignProductEmpiricalMeanMinimaxRisk n n ε δ
  let b := x ^ (2 / 3 : ℝ) * Real.log x
  let w := x ^ (1 / 6 : ℝ) * Real.log x
  let s := Real.sqrt x
  let g := x * vectorEmpiricalMeanSharpRate n n ε δ
  change (ENNReal.ofReal (s / 86400) ≤ R ∧ R ≤ ENNReal.ofReal (2 * s)) ∧
    (ENNReal.ofReal (c / 48 * b) ≤ M ∧ M ≤ ENNReal.ofReal (12288 * b)) ∧
    (c / 96 * w ≤ M.toReal / R.toReal ∧ M.toReal / R.toReal ≤ 1061683200 * w)
  have hRbounds : ENNReal.ofReal (s / 86400) ≤ R ∧ R ≤ ENNReal.ofReal (2 * s) := by
    dsimp only [R]
    rw [hδ]
    exact vectorSignProductMinimaxRisk_sqrtSample n hn hε ha
  have hMbounds : ENNReal.ofReal (c / 48 * b) ≤ M ∧ M ≤ ENNReal.ofReal (12288 * b) := by
    have hv := hM n n hn hn ε δ hε hε₁ hδ₀.le hδ₁ hΛ
    rcases hv with ⟨hvlo,hvhi⟩
    change ENNReal.ofReal (c * x * vectorEmpiricalMeanSharpRate n n ε δ) ≤ M at hvlo
    change M ≤ ENNReal.ofReal (6144 * x * vectorEmpiricalMeanSharpRate n n ε δ) at hvhi
    constructor
    · refine (ENNReal.ofReal_le_ofReal ?_).trans hvlo
      calc
        _ = c * (b / 48) := by ring
        _ ≤ c * g := mul_le_mul_of_nonneg_left hlo hc.le
        _ = _ := by dsimp [g]; ring
    · refine hvhi.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = 6144 * g := by dsimp [g]; ring
        _ ≤ 6144 * (2 * b) := mul_le_mul_of_nonneg_left hhi (by norm_num)
        _ = _ := by ring
  refine ⟨hRbounds,hMbounds,?_⟩
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hx.le _) (Real.log_nonneg hx1)
  have hw : b / s = w := by
    unfold b s w
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (x ^ (2 / 3 : ℝ) / x ^ (1 / 2 : ℝ)) * Real.log x := by ring
      _ = _ := by rw [← Real.rpow_sub hx]; norm_num
  have hRfin : R ≠ ⊤ := ne_of_lt (hRbounds.2.trans_lt ENNReal.ofReal_lt_top)
  have hMfin : M ≠ ⊤ := ne_of_lt (hMbounds.2.trans_lt ENNReal.ofReal_lt_top)
  have hRlo : s / 86400 ≤ R.toReal := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ s / 86400 by positivity)] using
      ENNReal.toReal_mono hRfin hRbounds.1
  have hRhi : R.toReal ≤ 2 * s := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2 * s by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hRbounds.2
  have hMlo : c / 48 * b ≤ M.toReal := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ c / 48 * b by positivity)] using
      ENNReal.toReal_mono hMfin hMbounds.1
  have hMhi : M.toReal ≤ 12288 * b := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 12288 * b by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hMbounds.2
  have hRpos : 0 < R.toReal := (by positivity : 0 < s / 86400).trans_le hRlo
  constructor
  · calc
      _ = (c / 48 * b) / (2 * s) := by rw [← hw]; ring
      _ ≤ M.toReal / (2 * s) := div_le_div_of_nonneg_right hMlo (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left ENNReal.toReal_nonneg hRpos hRhi
  · calc
      _ ≤ (12288 * b) / R.toReal := div_le_div_of_nonneg_right hMhi hRpos.le
      _ ≤ (12288 * b) / (s / 86400) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) hRlo
      _ = _ := by rw [← hw]; ring

end FormalDP
