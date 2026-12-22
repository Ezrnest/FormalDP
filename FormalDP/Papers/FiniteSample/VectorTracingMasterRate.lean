import FormalDP.Papers.FiniteSample.VectorRobustFingerprinting
import FormalDP.Papers.FiniteSample.VectorTracingComparison
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! From the exact binomial tracing inequality to the master-profile risk bound. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace FormalDP

/-- Rearrangement of the exact tracing inequality, without dropping the
binomial moment before taking the logarithm. -/
theorem vectorTracingValue_le_of_binomial {m n : ℕ} (hm : 0 < m)
    {b₁ b₃ D v δ α : ℝ} (hb₃ : 0 < b₃) (hb₃₁ : b₃ ≤ 49 / 100)
    (hv : 0 < v) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hTrace :
      let B := 1 + (16 * α / (m : ℝ)) * v
      let γ := Real.exp (-b₁ * D / (m : ℝ) ^ 2)
      49 / 100 ≤ (m : ℝ) * (γ * B ^ n + δ * (B ^ n - 1) / v)) :
    vectorTracingValue b₁ b₃ D (δ / v) m ≤ 16 * α * ((n : ℝ) * v) := by
  let q := δ / v
  let γ := Real.exp (-b₁ * D / (m : ℝ) ^ 2)
  let x := (16 * α / (m : ℝ)) * v
  let B := 1 + x
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 ≤ q := div_nonneg hδ hv.le
  have hγ : 0 < γ := Real.exp_pos _
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have htr : b₃ / (m : ℝ) ≤ γ * B ^ n + δ * (B ^ n - 1) / v := by
    apply (div_le_iff₀ hmR).mpr
    rw [mul_comm]
    exact hb₃₁.trans hTrace
  have hratio : (b₃ / (m : ℝ) + q) / (γ + q) ≤ B ^ n := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hγ hq)).mpr
    have he : δ * (B ^ n - 1) / v = q * (B ^ n - 1) := by dsimp [q]; ring
    rw [he] at htr
    nlinarith only [htr]
  have hlog := Real.log_le_log (show 0 < (b₃ / (m : ℝ) + q) / (γ + q) by positivity) hratio
  rw [Real.log_pow] at hlog
  have hlogB : Real.log B ≤ x := by
    have h := Real.log_le_sub_one_of_pos hB
    rwa [show B - 1 = x by dsimp [B]; ring] at h
  have hmax := max_le (show 0 ≤ (n : ℝ) * x by positivity)
    (hlog.trans (mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)))
  unfold vectorTracingValue
  change (m : ℝ) * max 0 (Real.log ((b₃ / (m : ℝ) + q) / (γ + q))) ≤ _
  calc
    _ ≤ (m : ℝ) * ((n : ℝ) * x) := mul_le_mul_of_nonneg_left hmax hmR.le
    _ = _ := by dsimp [x]; field_simp

/-- The per-row-count inequality gives a bound on the whole capped profile. -/
theorem vectorTracingMasterProfile_le_of_binomial (d n : ℕ) {b₁ b₂ b₃ v δ α : ℝ}
    (hb₃ : 0 < b₃) (hb₃₁ : b₃ ≤ 49 / 100) (hv : 0 < v) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hTrace : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ b₂ * Real.sqrt d →
      let B := 1 + (16 * α / (m : ℝ)) * v
      let γ := Real.exp (-b₁ * (d : ℝ) / (m : ℝ) ^ 2)
      49 / 100 ≤ (m : ℝ) * (γ * B ^ n + δ * (B ^ n - 1) / v)) :
    vectorTracingMasterProfile b₁ b₂ b₃ d (δ / v) ≤ 16 * α * ((n : ℝ) * v) := by
  unfold vectorTracingMasterProfile
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  rcases hx with he | ⟨m, hm, rfl⟩
  · rw [he]
    positivity
  · have hm' := Finset.mem_Icc.mp (show m ∈ Finset.Icc 2 ⌊b₂ * Real.sqrt d⌋₊ from hm)
    have hmD : (m : ℝ) ≤ b₂ * Real.sqrt d :=
      (Nat.le_floor_iff' (by omega)).mp hm'.2
    exact vectorTracingValue_le_of_binomial (by omega) hb₃ hb₃₁ hv hδ hα (hTrace m hm'.1 hmD)

private theorem vectorTracingMasterProfile_nonneg (b₁ b₂ b₃ D q : ℝ) :
    0 ≤ vectorTracingMasterProfile b₁ b₂ b₃ D q := by
  apply le_csSup
  · exact ((Finset.finite_toSet _).image _).insert _ |>.bddAbove
  · exact mem_insert _ _

/-- Convert the normalized expected-loss comparison into the squared-risk
diameter cap, including a possible zero squared risk. -/
theorem vectorTracingMasterProfile_squaredRisk_lower {d A G R : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hTrace : ∀ α : ℝ, 0 < α → α ≤ 1 / 16 → R ≤ d * α ^ 2 → G ≤ 16 * α * A) :
    d * min 1 (G ^ 2 / A ^ 2) / 256 ≤ R := by
  by_cases hb : d / 256 ≤ R
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le)
      (by norm_num)).trans (by simpa using hb)
  · have hsmall : R < d / 256 := lt_of_not_ge hb
    have hRG : G ^ 2 / A ^ 2 ≤ 256 * (R / d) := by
      rcases eq_or_lt_of_le hR with hzero | hpos
      · have hGzero : G = 0 := by
          by_contra! hne
          have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hne)
          let α := min (1 / 16 : ℝ) (G / (32 * A))
          have hα : 0 < α := lt_min (by norm_num) (by positivity)
          have hαup : α ≤ 1 / 16 := min_le_left _ _
          have hh := hTrace α hα hαup (by rw [← hzero]; positivity)
          have hv : 16 * α * A ≤ G / 2 := by
            calc
              _ ≤ 16 * (G / (32 * A)) * A := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hA.le
              _ = _ := by
                field_simp
                norm_num
          linarith
        rw [← hzero, hGzero]
        simp
      · let α := Real.sqrt (R / d)
        have hα : 0 < α := Real.sqrt_pos.2 (div_pos hpos hd)
        have hαsq : α ^ 2 = R / d := Real.sq_sqrt (div_nonneg hR hd.le)
        have hαup : α ≤ 1 / 16 := by
          apply (sq_le_sq₀ hα.le (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp
          rw [hαsq, div_le_iff₀ hd]
          linarith
        have hR' : R ≤ d * α ^ 2 := by
          rw [hαsq]
          field_simp
          norm_num
        have hh := hTrace α hα hαup hR'
        have hs := (sq_le_sq₀ hG (by positivity : 0 ≤ 16 * α * A)).2 hh
        apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
        rw [← hαsq]
        nlinarith only [hs]
    calc
      _ ≤ d * (G ^ 2 / A ^ 2) / 256 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le) (by norm_num)
      _ ≤ d * (256 * (R / d)) / 256 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRG hd.le) (by norm_num)
      _ = R := by field_simp

/-- Euclidean second-moment risks control the expected coordinate sum loss. -/
theorem vectorTraceL1_output_bound {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (a : E d) {α : ℝ} (hα : 0 ≤ α)
    (hRisk : (∫⁻ y, ENNReal.ofReal (‖y - a‖ ^ 2) ∂μ) ≤ ENNReal.ofReal ((d : ℝ) * α ^ 2)) :
    (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y a) ∂μ) ≤ ENNReal.ofReal ((d : ℝ) * α) := by
  have hl (y : E d) : vectorTraceL1 y a ≤ Real.sqrt (d : ℝ) * ‖y - a‖ := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ => abs_nonneg (y i - a i))
      (by positivity : 0 ≤ Real.sqrt (d : ℝ) * ‖y - a‖)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d => (1 : ℝ)) (fun j => |y j - a j|)
    simpa [vectorTraceL1, nsmul_eq_mul, sq_abs] using h
  let F := fun y : E d => ENNReal.ofReal ‖y - a‖
  have hF : Measurable F := by unfold F; fun_prop
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hF.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at hh
  have hSq : ∀ y : E d, F y ^ (2 : ℕ) = ENNReal.ofReal (‖y - a‖ ^ 2) :=
    fun y => (ENNReal.ofReal_pow (norm_nonneg _) _).symm
  have hFint : (∫⁻ y, F y ∂μ) ≤ ENNReal.ofReal (Real.sqrt ((d : ℝ) * α ^ 2)) := by
    simp_rw [hSq] at hh
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact hh.trans (ENNReal.rpow_le_rpow hRisk (by norm_num))
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hl y)).trans ?_
  simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg (d : ℝ))]
  rw [lintegral_const_mul _ hF]
  refine (mul_le_mul_right hFint _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg (d : ℝ)), Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_sq hα]
  congr 1
  calc
    _ = (Real.sqrt (d : ℝ)) ^ 2 * α := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]


private theorem vectorTraceL1_of_worstCase {d n : ℕ}
    (M : Mechanism (VectorSignRecord d) (E d) n) {α : ℝ} (hα : 0 ≤ α)
    (hW : worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
      (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
      (ContinuousLinearMap.id ℝ (E d)) univ ≤ ENNReal.ofReal ((d : ℝ) * α ^ 2))
    (p : ProbabilityMeasure (VectorSignRecord d)) :
    (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y (∫ x, vectorSignRecordValue x ∂(p : Measure _)))
      ∂iidOutputLaw M (p : Measure _)) ≤ ENNReal.ofReal ((d : ℝ) * α) := by
  let P : Measure (VectorSignRecord d) := p
  letI : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (p : Measure (VectorSignRecord d)))
  let Q := iidOutputLaw M P
  letI : IsProbabilityMeasure Q := iidOutputLaw_isProbability M P
  let a := ∫ x, vectorSignRecordValue x ∂P
  have hw := (le_worstCaseQuadraticRisk
    (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
    (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
    (ContinuousLinearMap.id ℝ (E d)) univ p (mem_univ _)).trans hW
  let L := fun y : E d => ENNReal.ofReal (‖y - a‖ ^ 2)
  have hL : quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a = L := by
    funext y
    simp [quadraticLoss, L]
  have hm : Measurable L := ((measurable_id.sub measurable_const).norm.pow_const _).ennreal_ofReal
  change mechanismRisk M (iidLaw P n)
    (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a) ≤ _ at hw
  rw [hL, mechanismRisk_iidOutputLaw M P L hm] at hw
  change (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y a) ∂Q) ≤ _
  exact vectorTraceL1_output_bound Q a hα hw

/-- The population tracing bounds for the code family give a squared
risk lower bound from the master profile, including zero-risk and
diameter-saturation branches. -/
theorem vectorSignMinimaxRisk_tracingMaster_lower
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n) {ε δ b₁ b₂ b₃ : ℝ}
    (hε : 0 < ε)
    (hTrace : ∀ (M : Mechanism (VectorSignRecord d) (E d) n), IsApproxDP M ε δ →
      ∀ α : ℝ, 0 < α → α ≤ 1 / 16 →
      (∀ p : ProbabilityMeasure (VectorSignRecord d),
        (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y (∫ x, vectorSignRecordValue x ∂(p : Measure _)))
          ∂iidOutputLaw M (p : Measure _)) ≤ ENNReal.ofReal ((d : ℝ) * α)) →
      vectorTracingMasterProfile b₁ b₂ b₃ d (δ / (Real.exp ε - 1)) ≤
        16 * α * ((n : ℝ) * (Real.exp ε - 1))) :
    let v := Real.exp ε - 1
    let A := (n : ℝ) * v
    let G := vectorTracingMasterProfile b₁ b₂ b₃ d (δ / v)
    ENNReal.ofReal ((d : ℝ) * min 1 (G ^ 2 / A ^ 2) / 256) ≤
      vectorSignMinimaxRisk d n ε δ := by
  dsimp only
  let v := Real.exp ε - 1
  let A := (n : ℝ) * v
  let G := vectorTracingMasterProfile b₁ b₂ b₃ d (δ / v)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hv : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hA : 0 < A := mul_pos (by exact_mod_cast hn) hv
  have hG : 0 ≤ G := vectorTracingMasterProfile_nonneg _ _ _ _ _
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk
  apply (le_approxDPMinimaxRisk_iff _ _ _ _ _ _ _ _).mpr
  intro M hM
  let W := worstCaseQuadraticRisk (fun p : ProbabilityMeasure (VectorSignRecord d) => (p : Measure _))
    (fun p => ∫ x, vectorSignRecordValue x ∂(p : Measure _)) M
    (ContinuousLinearMap.id ℝ (E d)) univ
  change ENNReal.ofReal ((d : ℝ) * min 1 (G ^ 2 / A ^ 2) / 256) ≤ W
  by_cases hWt : W = ⊤
  · simp [hWt]
  let R := W.toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hW : ENNReal.ofReal R = W := ENNReal.ofReal_toReal hWt
  have hl := vectorTracingMasterProfile_squaredRisk_lower hdR hA hG hR (by
    intro α hα hαup hRα
    exact hTrace M hM α hα hαup
      (vectorTraceL1_of_worstCase M hα.le (hW.ge.trans (ENNReal.ofReal_le_ofReal hRα))))
  exact (ENNReal.ofReal_le_ofReal hl).trans hW.le

private theorem vectorTracingLogCap_eq_privacyLog (d : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) :
    vectorTracingLogCap d (δ / (Real.exp ε - 1)) = vectorMeanPrivacyLog d ε δ := by
  have hv : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rcases eq_or_lt_of_le hδ with he | he
  · simp [← he, vectorTracingLogCap, vectorMeanPrivacyLog]
  · unfold vectorTracingLogCap vectorMeanPrivacyLog relativeGaussianLog
    rw [if_neg (div_pos he hv).ne', if_neg he.ne']
    congr 2
    field_simp

/-- Comparing the tracing profile with the privacy parameters using a universal dimension
threshold and the same constant in its hypothesis and conclusion. -/
theorem vectorTracingMasterProfile_meaningful_defect_parameters
    {b₁ b₂ b₃ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    ∃ d₀ : ℕ, ∀ ω : ℝ, 0 < ω → ∃ c : ℝ, 0 < c ∧
    ∀ (d n : ℕ) (ε δ : ℝ),
      d₀ ≤ d → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ δ →
      let A := (n : ℝ) * (Real.exp ε - 1)
      let q := δ / (Real.exp ε - 1)
      q ≤ c * (1 + min (Real.sqrt (d : ℝ)) A) ^ (-(1 + ω)) →
      c * min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / A ^ 2) ≤
        min 1 (vectorTracingMasterProfile b₁ b₂ b₃ d q ^ 2 / A ^ 2) := by
  obtain ⟨d₀, h⟩ := vectorTracingMasterProfile_meaningful_defect hb₁ hb₂ hb₃
  refine ⟨d₀, ?_⟩
  intro ω hω
  obtain ⟨c, C, hc, hC, hh⟩ := h ω hω
  refine ⟨min c C, lt_min hc hC, ?_⟩
  intro d n ε δ hd hn hε _hε1 hδ A q hcond
  have hv : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hA : 0 < A := mul_pos (by exact_mod_cast (show 0 < n by omega)) hv
  have hq : 0 ≤ q := div_nonneg hδ hv.le
  have hcond' : q ≤ c * (1 + min (Real.sqrt (d : ℝ)) A) ^ (-(1+ω)) :=
    hcond.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have h := hh d A q hd hA hq hcond'
  rw [vectorTracingLogCap_eq_privacyLog d hε hδ] at h
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ?_).trans h
  apply le_min zero_le_one
  apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  unfold vectorMeanPrivacyLog
  split_ifs
  · positivity
  · unfold relativeGaussianLog
    positivity


private theorem sourceTracing_code_parameters {d m : ℕ} (hm : 2 ≤ m)
    (hmd : (m : ℝ) ≤ (1 / 300 : ℝ) * Real.sqrt (d : ℝ)) :
    let γ := Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) / (m : ℝ)^2)
    0 < γ ∧ γ < 1 / 10 ∧ 8192 * (m : ℝ)^2 * Real.log (1 / γ) ≤ d := by
  dsimp only
  let x := (1 / 8192 : ℝ) * (d : ℝ) / (m : ℝ)^2
  let γ := Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) / (m : ℝ)^2)
  have hγeq : γ = Real.exp (-x) := by
    dsimp [γ, x]
    congr 1
    ring
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hSq := (sq_le_sq₀ hmR.le (by positivity : 0 ≤ (1 / 300 : ℝ) * Real.sqrt (d : ℝ))).2 hmd
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hSq
  have hlog : Real.log 10 ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have hx : Real.log 10 < x := by
    refine hlog.trans_lt ?_
    apply (lt_div_iff₀ (sq_pos_of_pos hmR)).2
    have hPos := sq_pos_of_pos hmR
    nlinarith only [hSq, hPos]
  change 0 < γ ∧ γ < 1 / 10 ∧ 8192 * (m : ℝ)^2 * Real.log (1 / γ) ≤ d
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · rw [hγeq]
    have hh := Real.exp_lt_exp.mpr (neg_lt_neg hx)
    rw [Real.exp_neg (Real.log 10), Real.exp_log (by norm_num : (0 : ℝ) < 10)] at hh
    simpa only [one_div] using hh
  · rw [one_div, Real.log_inv, hγeq, Real.log_exp, neg_neg]
    apply le_of_eq
    dsimp [x]
    field_simp

/-- The tracing profile gives an unconditional minimax lower bound with
explicit constants from the robust sign tracing construction. -/
theorem vectorSignMinimaxRisk_sourceTracing_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    let v := Real.exp ε - 1
    let A := (n : ℝ) * v
    let G := vectorTracingMasterProfile (1 / 8192) (1 / 300) (49 / 100) d (δ / v)
    ENNReal.ofReal ((d : ℝ) * min 1 (G ^ 2 / A ^ 2) / 256) ≤
      vectorSignMinimaxRisk d n ε δ := by
  apply vectorSignMinimaxRisk_tracingMaster_lower d n hd hn hε
  intro M hM α hα hαup hR
  refine vectorTracingMasterProfile_le_of_binomial d n (by norm_num) le_rfl
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) hδ hα.le ?_
  intro m hm hmd
  obtain ⟨hγ, hγ1, hLen⟩ := sourceTracing_code_parameters (d := d) hm hmd
  exact vectorPopulationTracing_exact hd hm hε hδ hα hαup hγ hγ1 hLen M hM (by
    intro p
    simpa only [mul_comm] using hR p)

/-- The direct tracing proof of the small relative-defect privacy lower
term for all dimensions above a universal threshold. -/
theorem vectorSignMinimaxRisk_sourceTracing_meaningful_lower :
    ∃ d₀ : ℕ, ∀ ω : ℝ, 0 < ω → ∃ c : ℝ, 0 < c ∧
    ∀ (d n : ℕ) (ε δ : ℝ),
      0 < d → d₀ ≤ d → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 ≤ δ →
      let A := (n : ℝ) * (Real.exp ε - 1)
      let q := δ / (Real.exp ε - 1)
      q ≤ c * (1 + min (Real.sqrt (d : ℝ)) A) ^ (-(1 + ω)) →
      ENNReal.ofReal (c * ((d : ℝ) * min 1 ((d : ℝ) * vectorMeanPrivacyLog d ε δ / A ^ 2)) / 256)
        ≤ vectorSignMinimaxRisk d n ε δ := by
  obtain ⟨d₀, h⟩ := vectorTracingMasterProfile_meaningful_defect_parameters
    (b₁ := 1 / 8192) (b₂ := 1 / 300) (b₃ := 49 / 100) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨d₀, ?_⟩
  intro ω hω
  obtain ⟨c, hc, hh⟩ := h ω hω
  refine ⟨c, hc, ?_⟩
  intro d n ε δ hd hd₀ hn hε hε1 hδ A q hcond
  have hCmp := hh d n ε δ hd₀ hn hε hε1 hδ hcond
  have hSign := vectorSignMinimaxRisk_sourceTracing_lower d n hd (by omega) hε hδ
  refine (ENNReal.ofReal_le_ofReal ?_).trans hSign
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hCmp (Nat.cast_nonneg _)

end FormalDP
