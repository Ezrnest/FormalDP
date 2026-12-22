import FormalDP.Privacy.GDP.Gaussian
import FormalDP.Privacy.ApproximateDP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Gaussian calibration at the relative additive privacy scale. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace FormalDP

private theorem exp_sub_exp_le (a b : ℝ) :
    Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at he
  nlinarith

private theorem gaussian_rn_sub_le {μ ε : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2)) - ENNReal.ofReal (Real.exp ε) ≤
      ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2)) *
        ENNReal.ofReal (μ * max (x - (ε / μ + μ / 2)) 0) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : ε ≤ μ * x - μ ^ 2 / 2
  · refine (exp_sub_exp_le _ _).trans ?_
    have he : μ * x - μ ^ 2 / 2 - ε = μ * (x - (ε / μ + μ / 2)) := by
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ.le)
      (Real.exp_pos _).le
  · have hn : Real.exp (μ * x - μ ^ 2 / 2) ≤ Real.exp ε := Real.exp_le_exp.mpr (le_of_not_ge h)
    exact (sub_nonpos.mpr hn).trans (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hμ.le (le_max_right _ _)))

/-- The directed Gaussian privacy discrepancy has the tail-density bound
with the leading factor `μ`, for a nonnegative standardized threshold. -/
theorem gaussian_testingAdvantage_le_tail_density {μ ε : ℝ} (hμ : 0 < μ)
    (hthreshold : 0 ≤ ε / μ - μ / 2) :
    testingAdvantage (gaussianReal 0 1) (gaussianReal μ 1) (approxDPFactor ε) ≤
      ENNReal.ofReal (μ * gaussianPDFReal 0 1 (ε / μ - μ / 2)) := by
  let G₀ := gaussianReal 0 1
  let G₁ := gaussianReal μ 1
  let b := ε / μ - μ / 2
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (μ * max (x - (ε / μ + μ / 2)) 0)
  have hg : Measurable g := by unfold g; fun_prop
  have hac : G₁ ≪ G₀ :=
    (gaussianReal_absolutelyContinuous μ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
  change testingAdvantage G₀ G₁ (ENNReal.ofReal (Real.exp ε)) ≤
    ENNReal.ofReal (μ * gaussianPDFReal 0 1 b)
  rw [testingAdvantage_eq_lintegral_rnDeriv_sub _ _ hac _ ENNReal.ofReal_ne_top]
  refine (show _ ≤ ∫⁻ x, G₁.rnDeriv G₀ x * g x ∂G₀ from lintegral_mono_ae ?_).trans ?_
  · filter_upwards [rnDeriv_gaussianReal_ratio μ 0 1 (by norm_num)] with x hx
    rw [show G₁.rnDeriv G₀ x = (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) x from rfl,
      hx]
    simp only [NNReal.coe_one, sub_zero, div_one, zero_pow (by decide : 2 ≠ 0), zero_sub, mul_one, neg_div]
    simpa only [g, sub_eq_add_neg] using gaussian_rn_sub_le (ε := ε) hμ x
  rw [lintegral_rnDeriv_mul hac hg.aemeasurable]
  have hmap : G₀.map (fun x : ℝ => x + μ) = G₁ := by
    simp [G₀, G₁, gaussianReal_map_add_const]
  rw [← hmap, lintegral_map hg (by fun_prop : Measurable (fun x : ℝ => x + μ))]
  have hpoint (x : ℝ) : g (x + μ) ≤
      (Ioi b).indicator (fun y : ℝ => ENNReal.ofReal (μ * y)) x := by
    have he : x + μ - (ε / μ + μ / 2) = x - b := by dsimp [b]; ring
    unfold g
    rw [he]
    by_cases hx : x ∈ Ioi b
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hthreshold)
        (hthreshold.trans (le_of_lt hx))) hμ.le
    · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero,
        ENNReal.ofReal_zero]
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_indicator measurableSet_Ioi]
  have hi : Integrable (fun x : ℝ => μ * x) (G₀.restrict (Ioi b)) :=
    (((memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1).integrable (by norm_num)).const_mul μ).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_const_mul, standardNormal_tail_firstMoment]
  · filter_upwards [ae_restrict_mem (μ := G₀) (measurableSet_Ioi : MeasurableSet (Ioi b))] with x hx
    exact mul_nonneg hμ.le (hthreshold.trans (le_of_lt hx))

private theorem exp_sub_one_le_twice {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp ε - 1 ≤ 2 * ε := by
  have h : Real.exp ((1 - ε) • (0 : ℝ) + ε • (1 : ℝ)) ≤
      (1 - ε) • Real.exp 0 + ε • Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hε1) hε (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  nlinarith [mul_nonneg hε (sub_nonneg.mpr Real.exp_one_lt_three.le)]

/-- The relative logarithm governing the Gaussian standard deviation. -/
def relativeGaussianLog (ε δ : ℝ) : ℝ :=
  1 + max 0 (Real.log ((Real.exp ε - 1) / δ))

/-- A zCDP-free conversion of calibrated GDP at the relative Gaussian scale. -/
theorem IsGDP.isApproxDP_relativeGaussian {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {n : ℕ} (M : Mechanism X Z n) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hM : IsGDP M ((Real.exp ε - 1) / (8 * Real.sqrt (relativeGaussianLog ε δ)))) :
    IsApproxDP M ε δ := by
  let v := Real.exp ε - 1
  let J := relativeGaussianLog ε δ
  let s := Real.sqrt J
  let μ := v / (8 * s)
  let b := ε / μ - μ / 2
  have hv : 0 < v := by
    dsimp [v]
    linarith [Real.one_lt_exp_iff.mpr hε]
  have hvε : v ≤ 2 * ε := exp_sub_one_le_twice hε.le hε1
  have hJ : 1 ≤ J := by
    dsimp [J, relativeGaussianLog, v]
    linarith [le_max_left 0 (Real.log ((Real.exp ε - 1) / δ))]
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hJ
  have hs0 : 0 < s := by linarith
  have hμ : 0 < μ := div_pos hv (by positivity)
  have hh : 4 * s ≤ ε / μ := by
    apply (le_div_iff₀ hμ).mpr
    have hm : 4 * s * μ = v / 2 := by
      dsimp [μ]
      field_simp
      ring
    rw [hm]
    linarith
  have hμ4 : μ ≤ 1 / 4 := (div_le_iff₀ (by positivity : 0 < 8 * s)).2 (by linarith)
  have hb : 2 * s ≤ b := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := by linarith
  have hs2 : s ^ 2 = J := Real.sq_sqrt (by linarith)
  have hb2 : J ≤ b ^ 2 / 2 := by
    nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ 2 * s) hb0).2 hb]
  have hpdf : gaussianPDFReal 0 1 b ≤ Real.exp (-J) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hnorm : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    calc
      _ ≤ 1 * Real.exp (-(b ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
      _ ≤ _ := by simpa only [one_mul] using Real.exp_le_exp.mpr (show -(b ^ 2) / 2 ≤ -J by linarith)
  have hμv : μ ≤ v := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * s)).2
    nlinarith [mul_nonneg hv.le (show 0 ≤ s - 1 by linarith)]
  have hlog : Real.log (v / δ) ≤ J := by
    dsimp [J, relativeGaussianLog, v]
    linarith [le_max_right 0 (Real.log ((Real.exp ε - 1) / δ))]
  have hδv : Real.exp (-J) ≤ δ / v := by
    calc
      _ ≤ Real.exp (-Real.log (v / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hv hδ), inv_div]
  apply isApproxDP_of_testingAdvantage
  intro S T hST
  exact (hM.testingAdvantage_le M S T hST _).trans
    ((gaussian_testingAdvantage_le_tail_density hμ hb0).trans
      (ENNReal.ofReal_le_ofReal (calc
        μ * gaussianPDFReal 0 1 b ≤ μ * Real.exp (-J) := mul_le_mul_of_nonneg_left hpdf hμ.le
        _ ≤ v * Real.exp (-J) := mul_le_mul_of_nonneg_right hμv (Real.exp_pos _).le
        _ ≤ v * (δ / v) := mul_le_mul_of_nonneg_left hδv hv.le
        _ = δ := by field_simp)))

/-- The independent-coordinate Gaussian release at the relative
logarithmic scale. This includes zero sensitivity with zero noise. -/
theorem isApproxDP_gaussianMechanism_relative {X : Type*} [MeasurableSpace X] {n d : ℕ}
    (q : Dataset X n → E d) (hq : Measurable q) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hsens : ∀ S T, Adjacent S T → ‖q T - q S‖ ≤ Δ) :
    IsApproxDP (gaussianMechanism q hq
      ⟨(Δ / ((Real.exp ε - 1) / (8 * Real.sqrt (relativeGaussianLog ε δ)))) ^ 2,
        sq_nonneg _⟩) ε δ := by
  apply IsGDP.isApproxDP_relativeGaussian _ hε hε1 hδ
  apply isGDP_gaussianMechanism_calibrated q hq Δ _ hΔ _ hsens
  have hv : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hJ : 0 < relativeGaussianLog ε δ := by
    unfold relativeGaussianLog
    linarith [le_max_left (0 : ℝ) (Real.log ((Real.exp ε - 1) / δ))]
  exact div_pos hv (by positivity)


/-- For additive-only privacy the Gaussian GDP parameter can be set to δ/2. -/
theorem IsGDP.isApproxDP_additiveGaussian {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {n : ℕ} (M : Mechanism X Z n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : IsGDP M (δ / 2)) : IsApproxDP M 0 δ := by
  let μ := δ / 2
  let ε' := μ ^ 2 / 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ2 : μ ≤ 1 / 2 := by dsimp [μ]; linarith
  have hε1 : ε' ≤ 1 := by dsimp [ε']; nlinarith
  have hz : ε' / μ - μ / 2 = 0 := by
    dsimp [ε']
    field_simp
    ring
  have hpdf : gaussianPDFReal 0 1 0 ≤ 1 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, mul_one]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hDP : IsApproxDP M ε' μ := by
    apply isApproxDP_of_testingAdvantage
    intro S T hST
    refine (hM.testingAdvantage_le M S T hST _).trans
      ((gaussian_testingAdvantage_le_tail_density hμ (by rw [hz])).trans ?_)
    rw [hz]
    exact ENNReal.ofReal_le_ofReal (by simpa using mul_le_mul_of_nonneg_left hpdf hμ.le)
  have hscale : approxDPFactor ε' ≤ 1 + ENNReal.ofReal (μ ^ 2) := by
    rw [approxDPFactor, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg μ)]
    apply ENNReal.ofReal_le_ofReal
    have hb := exp_sub_one_le_twice (show 0 ≤ ε' by dsimp [ε']; positivity) hε1
    dsimp [ε'] at hb
    linarith
  have hsum : ENNReal.ofReal (μ ^ 2) + ENNReal.ofReal μ ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (sq_nonneg μ) hμ.le]
    apply ENNReal.ofReal_le_ofReal
    have hm : μ ^ 2 ≤ μ := by nlinarith
    dsimp [μ] at hm ⊢
    linarith
  intro S T hST A hA
  change M.kernel S A ≤ approxDPFactor 0 * M.kernel T A + approxDPDefect δ
  simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul, approxDPDefect]
  have hprob : M.kernel T A ≤ 1 := prob_le_one
  calc
    _ ≤ approxDPFactor ε' * M.kernel T A + ENNReal.ofReal μ := hDP S T hST A hA
    _ ≤ (1 + ENNReal.ofReal (μ ^ 2)) * M.kernel T A + ENNReal.ofReal μ := by gcongr
    _ = M.kernel T A + (ENNReal.ofReal (μ ^ 2) * M.kernel T A + ENNReal.ofReal μ) := by
      rw [add_mul, one_mul, add_assoc]
    _ ≤ M.kernel T A + (ENNReal.ofReal (μ ^ 2) + ENNReal.ofReal μ) := by
      have h := mul_le_mul_right hprob (ENNReal.ofReal (μ ^ 2))
      simpa using add_le_add_right (add_le_add_left h (ENNReal.ofReal μ)) (M.kernel T A)
    _ ≤ _ := by gcongr

/-- Gaussian release with standard deviation `2 Δ / δ` for additive-only privacy. -/
theorem isApproxDP_gaussianMechanism_additive {X : Type*} [MeasurableSpace X] {n d : ℕ}
    (q : Dataset X n → E d) (hq : Measurable q) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsens : ∀ S T, Adjacent S T → ‖q T - q S‖ ≤ Δ) :
    IsApproxDP (gaussianMechanism q hq ⟨(Δ / (δ / 2)) ^ 2, sq_nonneg _⟩) 0 δ := by
  apply IsGDP.isApproxDP_additiveGaussian _ hδ hδ1
  exact isGDP_gaussianMechanism_calibrated q hq Δ _ hΔ (by positivity) hsens

end FormalDP
