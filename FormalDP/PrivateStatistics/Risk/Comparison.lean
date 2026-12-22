import FormalDP.PrivateStatistics.Risk.Minimax
import Mathlib.Analysis.SpecificLimits.Basic
import FormalDP.Statistics.DQM.Comparison.SmoothComparison
import FormalDP.Statistics.Decision.Risk

/-!
# PrivateStatistics / Risk / Comparison

Uniform comparisons transfer maximal risk bounds between experiments and across charts.
-/

section

/-! Uniform real risk bounds imply upper bounds for the actual extended supremum.
Finiteness is required pointwise before toReal; the supremum may initially be infinite. -/
noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP

/-- A uniform bound controls the extended supremum, including empty parameter sets. -/
theorem normalized_iSup_le_of_uniform {Θ : Type*} (r : Θ → ℝ≥0∞) (A : Set Θ)
    (hf : ∀ t ∈ A, r t ≠ ⊤) {s C : ℝ} (hs : 0 < s)
    (h : ∀ t ∈ A, (r t).toReal / s ≤ C) :
    ENNReal.ofReal (s⁻¹) * (⨆ t : A, r t.val) ≤ ENNReal.ofReal C := by
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro t
  calc
    _ = ENNReal.ofReal ((r t.val).toReal / s) := by
      calc
        _ = ENNReal.ofReal (s⁻¹) * ENNReal.ofReal (r t.val).toReal := by
          rw [ENNReal.ofReal_toReal (hf t.val t.property)]
        _ = _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
          congr 1
          rw [div_eq_mul_inv, mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h t.val t.property)

/-- Vanishing uniform upper slack yields the normalized maximal-risk limsup bound. -/
theorem normalized_iSup_limsup_le_of_uniform {Θ : Type*}
    (r : ℕ → Θ → ℝ≥0∞) (A : ℕ → Set Θ) (s : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n t, r n t ≠ ⊤) (hs : ∀ᶠ n in atTop, 0 < s n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n, (r n t).toReal / s n < C + ε) :
    limsup (fun n => ENNReal.ofReal ((s n)⁻¹) * (⨆ t : A n, r n t.val)) atTop ≤
      ENNReal.ofReal C := by
  have hb (ε : ℝ) (hε : 0 < ε) :
      limsup (fun n => ENNReal.ofReal ((s n)⁻¹) * (⨆ t : A n, r n t.val)) atTop ≤
        ENNReal.ofReal (C + ε) := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [hs, h ε hε] with n hsn hn
    exact normalized_iSup_le_of_uniform (r n) (A n) (fun t _ => hf n t) hsn
      (fun t ht => (hn t ht).le)
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (C + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    have hreal : Tendsto (fun k : ℕ => C + 1 / ((k : ℝ) + 1)) atTop (𝓝 C) := by
      simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add C
    exact ENNReal.continuous_ofReal.tendsto C |>.comp hreal
  exact ge_of_tendsto ht (Eventually.of_forall (fun k : ℕ => hb (1 / ((k : ℝ) + 1)) (by positivity)))
/-- A finite positive limiting factor transports an extended limsup bound,
including infinite risks and zero target constants. -/
theorem limsup_mul_tendsto_le (a f : ℕ → ℝ≥0∞) {A C : ℝ≥0∞}
    (hA0 : A ≠ 0) (hAtop : A ≠ ⊤) (ha : Tendsto a atTop (𝓝 A))
    (hf : limsup f atTop ≤ C) :
    limsup (fun n => a n * f n) atTop ≤ A * C := by
  have hb := ENNReal.limsup_mul_le' (u := a) (v := f) (f := atTop)
    (Or.inl (ha.limsup_eq ▸ hA0)) (Or.inl (ha.limsup_eq ▸ hAtop))
  rw [ha.limsup_eq] at hb
  exact hb.trans (mul_le_mul' le_rfl hf)

/-- A multiplicative normalization tending to one preserves an extended limsup upper bound. -/
theorem limsup_mul_tendsto_one_le (a f : ℕ → ℝ≥0∞) {C : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) (hf : limsup f atTop ≤ C) :
    limsup (fun n => a n * f n) atTop ≤ C := by
  simpa using limsup_mul_tendsto_le a f one_ne_zero ENNReal.one_ne_top ha hf
/-- Uniform absolute error converges to zero in the actual extended supremum.
This includes empty parameter sets and permits unbounded initial suprema. -/
theorem iSup_abs_ofReal_tendsto_zero_of_uniform {Θ : Type*}
    (f : ℕ → Θ → ℝ) (A : ℕ → Set Θ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n, |f n t| < ε) :
    Tendsto (fun n => ⨆ t : A n, ENNReal.ofReal |f n t.val|) atTop (𝓝 0) := by
  have hu := normalized_iSup_limsup_le_of_uniform
    (fun n t => ENNReal.ofReal |f n t|) A (fun _ => 1) 0
    (fun _ _ => ENNReal.ofReal_ne_top) (Eventually.of_forall fun _ => zero_lt_one) (by
      intro ε hε
      filter_upwards [h ε hε] with n hn
      intro t ht
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _), div_one, zero_add] using hn t ht)
  simp only [inv_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero] at hu
  exact tendsto_of_le_liminf_of_limsup_le bot_le hu

/-- The extended absolute-error supremum limit yields the real supremum
formulation. Every summand is finite; no boundedness of initial suprema is assumed. -/
theorem ciSup_abs_tendsto_zero_of_extended {Θ : Type*}
    (f : ℕ → Θ → ℝ) (A : ℕ → Set Θ)
    (h : Tendsto (fun n => ⨆ t : A n, ENNReal.ofReal |f n t.val|) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t : A n, |f n t.val|) atTop (𝓝 0) := by
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  simpa only [Function.comp_def, ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using ht


/-- Nonnegative uniform errors converge in their real supremum, including empty sets. -/
theorem ciSup_nonneg_tendsto_zero_of_uniform {Θ : Type*}
    (f : ℕ → Θ → ℝ) (A : ℕ → Set Θ) (hn : ∀ n θ, 0 ≤ f n θ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A n, f n θ < ε) :
    Tendsto (fun n => ⨆ θ : A n, f n θ.val) atTop (𝓝 0) := by
  have he := iSup_abs_ofReal_tendsto_zero_of_uniform f A (by
    simpa only [abs_of_nonneg (hn _ _)] using hu)
  simpa only [abs_of_nonneg (hn _ _)] using ciSup_abs_tendsto_zero_of_extended f A he
end FormalDP
end

end

section

/-! Uniform relative-risk transfer from good-chart bounds and negligible
localization failure, with the strictly positive compact efficiency lower bound. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- Uniform negligible failure probabilities preserve the good-chart relative
risk upper bound. The efficiency denominator varies with the parameter. -/
theorem uniform_relativeRisk_of_localization {Θ : Type*} (A : Set Θ)
    (risk failure : ℕ → Θ → ℝ≥0∞) (s : ℕ → ℝ) (C : Θ → ℝ)
    {c B a : ℝ} (hc : 0 < c) (hC : ∀ θ ∈ A, c ≤ C θ)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hp : ∀ n θ, failure n θ ≠ ⊤)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      risk n θ ≤ ENNReal.ofReal (s n * C θ * (a + ε)) + ENNReal.ofReal B * failure n θ)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      (failure n θ).toReal / s n < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      risk n θ ≠ ⊤ ∧ (risk n θ).toReal / (s n * C θ) < a + ε := by
  intro ε hε
  have hd : 0 < ε * c / (2 * (B + 1)) := by positivity
  filter_upwards [hs, hgood (ε / 2) (half_pos hε), htail _ hd] with n hn hgn htn
  intro θ hθ
  have hCθ := hc.trans_le (hC θ hθ)
  have hprod : ENNReal.ofReal B * failure n θ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp n θ)
  have hrhs : ENNReal.ofReal (s n * C θ * (a + ε / 2)) +
      ENNReal.ofReal B * failure n θ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hprod⟩
  have hr := ne_top_of_le_ne_top hrhs (hgn θ hθ)
  refine ⟨hr, ?_⟩
  have hrle := (ENNReal.toReal_le_toReal hr hrhs).mpr (hgn θ hθ)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hprod,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hB] at hrle
  have hprob := (div_lt_iff₀ hn).mp (htn θ hθ)
  have hmul := mul_le_mul_of_nonneg_left hprob.le hB
  have hfrac : B * (ε * c / (2 * (B + 1))) < ε * c / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have heq : B * (ε * c / (2 * (B + 1))) * 2 = B * (ε * c) / (B + 1) := by field_simp
    rw [heq]
    apply (div_lt_iff₀ (by positivity : 0 < B + 1)).mpr
    nlinarith
  have htailbound : B * (failure n θ).toReal < s n * C θ * (ε / 2) := by
    have hh := mul_lt_mul_of_pos_left hfrac hn
    have hcC := mul_le_mul_of_nonneg_left (hC θ hθ) (show 0 ≤ s n * ε / 2 by positivity)
    nlinarith
  apply (div_lt_iff₀ (mul_pos hn hCθ)).mpr
  nlinarith

/-- The same transfer controls the actual extended supremum of normalized
relative risks. Finiteness follows eventually from the risk inequality itself. -/
theorem relativeRisk_sup_limsup_of_localization {Θ : Type*} (A : Set Θ)
    (risk failure : ℕ → Θ → ℝ≥0∞) (s : ℕ → ℝ) (C : Θ → ℝ)
    {c B a : ℝ} (hc : 0 < c) (hC : ∀ θ ∈ A, c ≤ C θ)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hp : ∀ n θ, failure n θ ≠ ⊤)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      risk n θ ≤ ENNReal.ofReal (s n * C θ * (a + ε)) + ENNReal.ofReal B * failure n θ)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      (failure n θ).toReal / s n < ε) :
    limsup (fun n => ⨆ θ : A,
      ENNReal.ofReal ((s n * C θ.val)⁻¹) * risk n θ.val) atTop ≤ ENNReal.ofReal a := by
  have hu := uniform_relativeRisk_of_localization A risk failure s C hc hC hB ha hs hp hgood htail
  have hb (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, (⨆ θ : A, ENNReal.ofReal ((s n * C θ.val)⁻¹) * risk n θ.val) ≤
        ENNReal.ofReal (a + ε) := by
    filter_upwards [hs, hu ε hε] with n hn hun
    apply iSup_le
    intro θ
    have hpos : 0 < s n * C θ.val := mul_pos hn (hc.trans_le (hC θ.val θ.property))
    have hθ := hun θ.val θ.property
    calc
      _ = ENNReal.ofReal ((risk n θ.val).toReal / (s n * C θ.val)) := by
        nth_rw 1 [← ENNReal.ofReal_toReal hθ.1]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
        congr 1
        rw [div_eq_mul_inv, mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hθ.2.le
  have hlim (ε : ℝ) (hε : 0 < ε) := limsup_le_of_le (by isBoundedDefault) (hb ε hε)
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (a + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    apply ENNReal.continuous_ofReal.tendsto a |>.comp
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add a
  exact ge_of_tendsto ht (Eventually.of_forall fun k => hlim _ (by positivity))
end FormalDP
end

end

section

/-! Smooth comparison experiments constructed from the original pointwise DQM
model, with bounded risks uniformly close on every fixed root-n local window.
This supplies the actual-model transfer step for the sampling endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.CentralDQMDensityModel
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)

/-- Construct a smooth comparison model, then transfer every bounded randomized
risk on the original fixed local window. The choice of model and neighborhood
is independent of sample size, parameter, mechanism and bounded loss. -/
theorem exists_smoothDQM_uniform_risk_comparison
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : M.center ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨M.center, hθ⟩ - M.derivative‖ ≤ η ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density M.center x) =
        μ.withDensity (fun x => M.density M.center x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
        θ.val ∈ V ∧ ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
          (∀ z, loss z ≤ B) →
          |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
            (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  have hden : 0 < 4 * (B : ℝ) * R + 2 := by positivity
  let δ : ℝ := min η (ε / (4 * (B : ℝ) * R + 2))
  have hδ : 0 < δ := lt_min hη (div_pos hε hden)
  obtain ⟨V, hV, hVU, hθ, N, hroot, hd, hc, hI, hlaw⟩ := M.exists_smoothDQM_comparison hδ
  let C := M.restrict V hV hVU hθ
  let θc : V := ⟨M.center, hθ⟩
  have hroot' : C.sqrtDensityMap θc.val = N.sqrtDensityMap θc.val := hroot.symm
  have hd' : ‖C.derivative - N.derivative θc‖ ≤ δ := by
    change ‖M.derivative - N.derivative ⟨M.center, hθ⟩‖ ≤ δ
    simpa only [norm_sub_rev] using hd
  have hcompare := C.iid_mechanismRisk_eventually_close_of_commonCenter (Z := Z)
    (N.toCentralDQM θc) rfl hroot' R hR B (ε / 2) (half_pos hε)
  dsimp only [DQMDensityModel.toCentralDQM] at hcompare
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hθ)
  have hn : Tendsto (fun n : ℕ => R / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨V, hV, hVU, hθ, N, hd.trans (min_le_left _ _), hc, hI, hlaw, ?_⟩
  filter_upwards [hcompare, hn.eventually (gt_mem_nhds hr)] with n hn hsmall
  intro θ hlocal
  have hθV : θ.val ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hlocal.trans_lt hsmall)
  refine ⟨hθV, ?_⟩
  intro K loss hl hb
  have hc := hn ⟨θ.val, hθV⟩ hlocal K loss hl hb
  apply hc.trans
  have hscale : 2 * (B : ℝ) * (δ * R) ≤ ε / 2 := by
    have he := div_mul_cancel₀ ε hden.ne'
    have hnonneg : 0 ≤ ε / (4 * (B : ℝ) * R + 2) := (div_pos hε hden).le
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right η (ε / (4 * (B : ℝ) * R + 2))) hR)
      (show 0 ≤ 2 * (B : ℝ) by positivity)
    dsimp [δ]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hR)
    (show 0 ≤ 2 * (B : ℝ) by positivity)
  linarith

/-- Transfer the genuine normalized quadratic risk of a clipped estimator from
the smooth experiment to the original experiment. The right-hand risk may be
infinite. The model is chosen before n, the local parameter and the estimator;
no continuity of the original Fisher information is assumed. -/
theorem exists_smoothDQM_quadratic_risk_transfer
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℝ) (hR : 0 ≤ R) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : M.center ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨M.center, hθ⟩ - M.derivative‖ ≤ η ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density M.center x) =
        μ.withDensity (fun x => M.density M.center x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
        θ.val ∈ V ∧ ∀ K : EstimatorKernel X n p,
          ENNReal.ofReal (n : ℝ) * quadraticRisk
            (weightedClipMechanism K W M.center (rootNClipRadius W R n))
            (iidLaw (μ.withDensity fun x => N.density θ.val x) n) W θ.val ≤
          ENNReal.ofReal (n : ℝ) * quadraticRisk K
            (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val + ENNReal.ofReal ε := by
  let B : ℝ≥0 := ⟨4 * ‖W‖ * R ^ 2, by positivity⟩
  obtain ⟨V, hV, hVU, hθ, N, hd, hc, hI, hlaw, ht⟩ :=
    M.exists_smoothDQM_uniform_risk_comparison (Z := E p) R hR B η hη hε
  refine ⟨V, hV, hVU, hθ, N, hd, hc, hI, hlaw, ?_⟩
  filter_upwards [ht] with n hn
  intro θ hlocal
  obtain ⟨hθV, hcompare⟩ := hn θ hlocal
  refine ⟨hθV, ?_⟩
  intro K
  let P := iidLaw (μ.withDensity fun x => M.density θ.val x) n
  let Q := iidLaw (μ.withDensity fun x => N.density θ.val x) n
  letI : IsProbabilityMeasure (μ.withDensity fun x => N.density θ.val x) := N.probability ⟨θ.val, hθV⟩
  let loss : E p → ℝ≥0∞ := fun z => ENNReal.ofReal (n : ℝ) *
    quadraticLoss W θ.val (weightedRadialClip W M.center (rootNClipRadius W R n) z)
  have hl : Measurable loss := measurable_const.mul ((measurable_quadraticLoss W θ.val).comp
    (weightedRadialClip_measurable W M.center _))
  have hb : ∀ z, loss z ≤ B := by
    intro z
    exact (rootN_quadraticLoss_clip_bound W hW M.center hR n θ.val hlocal z).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (by positivity))
  have hp : mechanismRisk K P loss ≠ ∞ := ne_of_lt
    ((mechanismRisk_le_bound K P loss B hb).trans_lt ENNReal.coe_lt_top)
  have hq : mechanismRisk K Q loss ≠ ∞ := ne_of_lt
    ((mechanismRisk_le_bound K Q loss B hb).trans_lt ENNReal.coe_lt_top)
  have hdif := hcompare K loss hl hb
  have he : mechanismRisk K Q loss ≤ mechanismRisk K P loss + ENNReal.ofReal ε := by
    calc
      _ = ENNReal.ofReal (mechanismRisk K Q loss).toReal := (ENNReal.ofReal_toReal hq).symm
      _ ≤ ENNReal.ofReal ((mechanismRisk K P loss).toReal + ε) := by
        apply ENNReal.ofReal_le_ofReal
        have hh := (abs_le.mp hdif).1
        change -ε ≤ (mechanismRisk K P loss).toReal - (mechanismRisk K Q loss).toReal at hh
        linarith
      _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hp]
  have hm := quadraticRisk_weightedClipMechanism_le K P W hW M.center _
    (rootNClipRadius_nonneg W hR n) θ.val (weightedNorm_le_rootNClipRadius W M.center θ.val hlocal)
  dsimp only [loss] at he
  rw [mechanismRisk_scaled_clip, mechanismRisk_scaled_clip] at he
  exact he.trans (add_le_add (mul_le_mul_right hm _) le_rfl)

end FormalDP.CentralDQMDensityModel

namespace FormalDP.DQMDensityModel
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Construct a smooth comparison model, then transfer every bounded randomized
risk on the original fixed local window. The choice of model and neighborhood
is independent of sample size, parameter, mechanism and bounded loss. -/
theorem exists_smoothDQM_uniform_risk_comparison (θ₀ : U)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : θ₀.val ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨θ₀.val, hθ⟩ - M.derivative θ₀‖ ≤ η ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density θ₀.val x) =
        μ.withDensity (fun x => M.density θ₀.val x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
        θ.val ∈ V ∧ ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
          (∀ z, loss z ≤ B) →
          |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
            (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  exact (M.toCentralDQM θ₀).exists_smoothDQM_uniform_risk_comparison
    R hR B η hη hε

/-- Transfer the genuine normalized quadratic risk of a clipped estimator from
the smooth experiment to the original experiment. The right-hand risk may be
infinite. The model is chosen before n, the local parameter and the estimator;
no continuity of the original Fisher information is assumed. -/
theorem exists_smoothDQM_quadratic_risk_transfer (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℝ) (hR : 0 ≤ R) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : θ₀.val ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨θ₀.val, hθ⟩ - M.derivative θ₀‖ ≤ η ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density θ₀.val x) =
        μ.withDensity (fun x => M.density θ₀.val x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
        θ.val ∈ V ∧ ∀ K : EstimatorKernel X n p,
          ENNReal.ofReal (n : ℝ) * quadraticRisk
            (weightedClipMechanism K W θ₀.val (rootNClipRadius W R n))
            (iidLaw (μ.withDensity fun x => N.density θ.val x) n) W θ.val ≤
          ENNReal.ofReal (n : ℝ) * quadraticRisk K
            (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val + ENNReal.ofReal ε := by
  exact (M.toCentralDQM θ₀).exists_smoothDQM_quadratic_risk_transfer
    W hW R hR η hη hε

end FormalDP.DQMDensityModel
end

end
