import FormalDP.Privacy.GDP.Basic
import FormalDP.Privacy.Gaussian
import FormalDP.Probability.GaussianSimulation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian testing comparisons and privacy calibration

The comparisons use actual affine Gaussian randomizations of the reference
experiment, so privacy follows from testing data processing.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace FormalDP

/-- Scalar Gaussian attenuation with independent noise of variance v. -/
def gaussianAffineKernel (c : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (c * x) v
  measurable' := measurable_gaussianReal.comp (f := fun x : ℝ => (c * x, v)) (by fun_prop)

instance gaussianAffineKernel_markov (c : ℝ) (v : ℝ≥0) : IsMarkovKernel (gaussianAffineKernel c v) :=
  ⟨fun x => show IsProbabilityMeasure (gaussianReal (c * x) v) from inferInstance⟩

/-- Its output is the convolution of the scaled input with independent noise. -/
theorem bind_gaussianAffineKernel (P : Measure ℝ) (c : ℝ) (v : ℝ≥0) :
    P.bind (gaussianAffineKernel c v) = (P.map (fun x => c * x)) ∗ gaussianReal 0 v := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_bind (gaussianAffineKernel c v).aemeasurable hf.aemeasurable,
    Measure.lintegral_conv hf, lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro x
  change (∫⁻ y, f y ∂gaussianReal (c * x) v) = _
  have he : gaussianReal (c * x) v = (gaussianReal 0 v).map (fun y => c * x + y) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [he, lintegral_map hf (by fun_prop)]

/-- Exact mean and variance of the randomized reference experiment. -/
theorem gaussianReal_bind_affineKernel (m c : ℝ) (w v : ℝ≥0) :
    (gaussianReal m w).bind (gaussianAffineKernel c v) =
      gaussianReal (c * m) ((c ^ 2).toNNReal * w + v) := by
  rw [bind_gaussianAffineKernel, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  congr 2
  ext
  simp [Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- Attenuation and added noise decrease the Gaussian testing parameter. -/
theorem gaussianTradeoff_mul_le (μ c : ℝ) (hc : c ^ 2 ≤ 1) (a : ℝ≥0∞) :
    gaussianTradeoff μ a ≤ gaussianTradeoff (c * μ) a := by
  let v := (1 - c ^ 2).toNNReal
  have hv : (c ^ 2).toNNReal * 1 + v = 1 := by
    ext
    simp [v, Real.toNNReal_of_nonneg (sq_nonneg c),
      Real.toNNReal_of_nonneg (sub_nonneg.mpr hc)]
  have hh := testTradeoff_kernel (gaussianReal 0 1) (gaussianReal μ 1) (gaussianAffineKernel c v) a
  simpa only [gaussianReal_bind_affineKernel, mul_zero, hv, gaussianTradeoff] using hh

/-- Reflection shows that the reference depends only on the absolute shift. -/
theorem gaussianTradeoff_neg (μ : ℝ) (a : ℝ≥0∞) :
    gaussianTradeoff (-μ) a = gaussianTradeoff μ a := by
  apply le_antisymm
  · simpa using gaussianTradeoff_mul_le (-μ) (-1) (by norm_num) a
  · simpa using gaussianTradeoff_mul_le μ (-1) (by norm_num) a

theorem gaussianTradeoff_abs (μ : ℝ) (a : ℝ≥0∞) :
    gaussianTradeoff |μ| a = gaussianTradeoff μ a := by
  rcases le_total 0 μ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, gaussianTradeoff_neg]

/-- Larger nonnegative privacy parameters yield smaller reference trade-offs. -/
theorem gaussianTradeoff_parameter_mono {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (a : ℝ≥0∞) :
    gaussianTradeoff ν a ≤ gaussianTradeoff μ a := by
  by_cases hν : ν = 0
  · have hμ0 : μ = 0 := by linarith
    simp [hν, hμ0]
  have hνp : 0 < ν := lt_of_le_of_ne (hμ.trans hμν) (Ne.symm hν)
  have hc : (μ / ν) ^ 2 ≤ 1 := by
    have h0 := div_nonneg hμ hνp.le
    have h1 := (div_le_one hνp).mpr hμν
    nlinarith
  simpa only [div_mul_cancel₀ μ hν] using gaussianTradeoff_mul_le ν (μ / ν) hc a

/-- Monotonicity of the actual GDP property under larger nonnegative budgets. -/
theorem isGDP_mono {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism X Z n) {μ ν : ℝ} (h : IsGDP M μ) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    IsGDP M ν := by
  intro S T hST a ha
  exact (gaussianTradeoff_parameter_mono hμ hμν a).trans (h S T hST a ha)

/-- Increasing the privacy budget preserves the guarantee. -/
theorem IsGDP.mono {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    {M : Mechanism X Z n} {μ ν : ℝ} (h : IsGDP M μ) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    IsGDP M ν :=
  isGDP_mono M h hμ hμν

/-- Exact affine transformation of a unit-variance Gaussian, including v=0. -/
theorem gaussianReal_map_standard_affine (m b : ℝ) (v : ℝ≥0) :
    (gaussianReal m 1).map (fun x => Real.sqrt (v : ℝ) * x + b) =
      gaussianReal (Real.sqrt (v : ℝ) * m + b) v := by
  change (gaussianReal m 1).map ((fun y => y + b) ∘ (fun x => Real.sqrt (v : ℝ) * x)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  ext
  simp [Real.sq_sqrt v.coe_nonneg]

/-- The reference pair simulates any equal-variance scalar Gaussian pair. -/
theorem gaussianTradeoff_le_gaussianReal (m₁ m₂ : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (a : ℝ≥0∞) :
    gaussianTradeoff ((m₂ - m₁) / Real.sqrt (v : ℝ)) a ≤
      testTradeoff (gaussianReal m₁ v) (gaussianReal m₂ v) a := by
  have hvp : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hm : Real.sqrt (v : ℝ) * ((m₂ - m₁) / Real.sqrt (v : ℝ)) + m₁ = m₂ := by
    field_simp
    nlinarith
  have hh := testTradeoff_map (gaussianReal 0 1)
    (gaussianReal ((m₂ - m₁) / Real.sqrt (v : ℝ)) 1)
    (fun x => Real.sqrt (v : ℝ) * x + m₁) (by fun_prop) a
  simpa only [gaussianReal_map_standard_affine, mul_zero, zero_add, hm, gaussianTradeoff] using hh

/-- Sensitivity calibration as an inequality between the actual Gaussian laws. -/
theorem gaussianTradeoff_le_gaussianReal_of_bound (m₁ m₂ : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    {μ : ℝ} (hs : |m₂ - m₁| ≤ Real.sqrt (v : ℝ) * μ) (a : ℝ≥0∞) :
    gaussianTradeoff μ a ≤ testTradeoff (gaussianReal m₁ v) (gaussianReal m₂ v) a := by
  have hvp : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hd : |(m₂ - m₁) / Real.sqrt (v : ℝ)| ≤ μ := by
    rw [abs_div, abs_of_pos hvp]
    exact (div_le_iff₀ hvp).mpr (by simpa only [mul_comm] using hs)
  have hh := gaussianTradeoff_parameter_mono (abs_nonneg ((m₂ - m₁) / Real.sqrt (v : ℝ))) hd a
  rw [gaussianTradeoff_abs] at hh
  exact hh.trans (gaussianTradeoff_le_gaussianReal m₁ m₂ v hv a)

/-- A scalar Gaussian release is GDP at the usual sensitivity/noise ratio. -/
theorem isGDP_gaussianReal_of_bound {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : Mechanism X ℝ n) (f : Dataset X n → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hlaw : ∀ S, M.kernel S = gaussianReal (f S) v) {μ : ℝ}
    (hs : ∀ S T, Adjacent S T → |f T - f S| ≤ Real.sqrt (v : ℝ) * μ) : IsGDP M μ := by
  intro S T hST a _
  rw [hlaw, hlaw]
  exact gaussianTradeoff_le_gaussianReal_of_bound (f S) (f T) v hv (hs S T hST) a

theorem isGDP_scalarGaussianMechanism_of_bound {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : Dataset X n → ℝ) (hf : Measurable f) (v : ℝ≥0) (hv : v ≠ 0) {μ : ℝ}
    (hs : ∀ S T, Adjacent S T → |f T - f S| ≤ Real.sqrt (v : ℝ) * μ) :
    IsGDP (scalarGaussianMechanism f hf v) μ :=
  isGDP_gaussianReal_of_bound _ f v hv (fun _ => rfl) hs

/-- Exact sensitivity calibration, including zero sensitivity and zero noise. -/
theorem isGDP_scalarGaussianMechanism_calibrated {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : Dataset X n → ℝ) (hf : Measurable f) (Δ μ : ℝ) (hΔ : 0 ≤ Δ) (hμ : 0 < μ)
    (hs : ∀ S T, Adjacent S T → |f T - f S| ≤ Δ) :
    IsGDP (scalarGaussianMechanism f hf ⟨(Δ / μ) ^ 2, sq_nonneg _⟩) μ := by
  by_cases hΔ0 : Δ = 0
  · apply isGDP_of_kernel_eq
    intro S T hST
    have he : f T = f S := sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (by simpa only [hΔ0] using hs S T hST) (abs_nonneg _)))
    change gaussianReal (f S) _ = gaussianReal (f T) _
    rw [he]
  · have hv : (⟨(Δ / μ) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
      intro he
      have hz := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
      have hp : 0 < (Δ / μ) ^ 2 := sq_pos_of_pos (div_pos (lt_of_le_of_ne hΔ (Ne.symm hΔ0)) hμ)
      exact hp.ne' hz
    apply isGDP_scalarGaussianMechanism_of_bound f hf _ hv
    intro S T hST
    change |f T - f S| ≤ Real.sqrt ((Δ / μ) ^ 2) * μ
    rw [Real.sqrt_sq (div_nonneg hΔ hμ.le), div_mul_cancel₀ Δ hμ.ne']
    exact hs S T hST

/-- A scalar reference plus independent orthogonal noise simulates the full
Euclidean Gaussian pair, in every dimension (including dimension zero). -/
theorem gaussianTradeoff_le_coordinateGaussian {p : ℕ} (b c : E p) (v : ℝ≥0)
    (hv : v ≠ 0) (a : ℝ≥0∞) (ha : a ≤ 1) :
    gaussianTradeoff (‖c - b‖ / Real.sqrt (v : ℝ)) a ≤
      testTradeoff (coordinateGaussian b v) (coordinateGaussian c v) a := by
  by_cases he : c = b
  · subst c
    rw [testTradeoff_self _ a ha]
    exact gaussianTradeoff_le_one_sub _ a ha
  have hn : ‖c - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  let u : E p := ‖c - b‖⁻¹ • (c - b)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_inv, hn]
  let s := Real.sqrt (v : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hvv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have hc : b + (s * (‖c-b‖ / s)) • u = c := by
    rw [mul_div_cancel₀ _ hs.ne']
    simp [u, smul_smul, hn]
  let F : ℝ × E p → E p := fun q => b + s • gaussianDirectionalReadout u q
  have hF : Measurable F := by unfold F gaussianDirectionalReadout; fun_prop
  have h0 : ((gaussianReal 0 1).prod (stdGaussian (E p))).map F =
      coordinateGaussian b v := by
    simpa only [mul_zero, zero_smul, add_zero, hvv] using
      gaussianDirectionalReadout_affine u b hu 0 s
  have h1 : ((gaussianReal (‖c-b‖ / s) 1).prod (stdGaussian (E p))).map F =
      coordinateGaussian c v := by
    simpa only [hc, hvv] using gaussianDirectionalReadout_affine u b hu (‖c-b‖ / s) s
  have hh := (testTradeoff_prod_right (gaussianReal 0 1)
    (gaussianReal (‖c-b‖ / s) 1) (stdGaussian (E p)) a).trans
    (testTradeoff_map _ _ F hF a)
  rw [h0, h1] at hh
  exact hh

/-- Euclidean sensitivity calibration for the actual coordinate Gaussian laws. -/
theorem gaussianTradeoff_le_coordinateGaussian_of_bound {p : ℕ} (b c : E p)
    (v : ℝ≥0) (hv : v ≠ 0) {μ : ℝ}
    (hs : ‖c-b‖ ≤ Real.sqrt (v : ℝ) * μ) (a : ℝ≥0∞) (ha : a ≤ 1) :
    gaussianTradeoff μ a ≤ testTradeoff (coordinateGaussian b v) (coordinateGaussian c v) a := by
  have hvp : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hd : ‖c-b‖ / Real.sqrt (v : ℝ) ≤ μ :=
    (div_le_iff₀ hvp).mpr (by simpa only [mul_comm] using hs)
  exact (gaussianTradeoff_parameter_mono (div_nonneg (norm_nonneg _) hvp.le) hd a).trans
    (gaussianTradeoff_le_coordinateGaussian b c v hv a ha)

/-- GDP of the existing Euclidean Gaussian mechanism at its sensitivity/noise ratio. -/
theorem isGDP_gaussianMechanism_of_bound {X : Type*} [MeasurableSpace X] {n p : ℕ}
    (f : Dataset X n → E p) (hf : Measurable f) (v : ℝ≥0) (hv : v ≠ 0) {μ : ℝ}
    (hs : ∀ S T, Adjacent S T → ‖f T - f S‖ ≤ Real.sqrt (v : ℝ) * μ) :
    IsGDP (gaussianMechanism f hf v) μ := by
  intro S T hST a ha
  rw [gaussianMechanism_apply, gaussianMechanism_apply]
  exact gaussianTradeoff_le_coordinateGaussian_of_bound (f S) (f T) v hv (hs S T hST) a ha

/-- Exact Euclidean GDP calibration, including zero sensitivity and zero noise. -/
theorem isGDP_gaussianMechanism_calibrated {X : Type*} [MeasurableSpace X] {n p : ℕ}
    (f : Dataset X n → E p) (hf : Measurable f) (Δ μ : ℝ) (hΔ : 0 ≤ Δ) (hμ : 0 < μ)
    (hs : ∀ S T, Adjacent S T → ‖f T - f S‖ ≤ Δ) :
    IsGDP (gaussianMechanism f hf ⟨(Δ / μ) ^ 2, sq_nonneg _⟩) μ := by
  by_cases hΔ0 : Δ = 0
  · apply isGDP_of_kernel_eq
    intro S T hST
    have he : f T = f S := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa only [hΔ0] using hs S T hST) (norm_nonneg _)))
    let v : ℝ≥0 := ⟨(Δ / μ) ^ 2, sq_nonneg _⟩
    exact (gaussianMechanism_apply f hf v S).trans
      ((congrArg (fun m => coordinateGaussian m v) he.symm).trans (gaussianMechanism_apply f hf v T).symm)
  · have hv : (⟨(Δ / μ) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
      intro he
      have hz := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
      have hp : 0 < (Δ / μ) ^ 2 := sq_pos_of_pos (div_pos (lt_of_le_of_ne hΔ (Ne.symm hΔ0)) hμ)
      exact hp.ne' hz
    apply isGDP_gaussianMechanism_of_bound f hf _ hv
    intro S T hST
    change ‖f T - f S‖ ≤ Real.sqrt ((Δ / μ) ^ 2) * μ
    rw [Real.sqrt_sq (div_nonneg hΔ hμ.le), div_mul_cancel₀ Δ hμ.ne']
    exact hs S T hST

/-- Two independent scalar Gaussian references are dominated by the reference
with the Euclidean combined parameter, including zero parameters. -/
theorem gaussianTradeoff_le_prod (μ ν : ℝ) (a : ℝ≥0∞) (ha : a ≤ 1) :
    gaussianTradeoff (Real.sqrt (μ ^ 2 + ν ^ 2)) a ≤
      testTradeoff ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((gaussianReal μ 1).prod (gaussianReal ν 1)) a := by
  let m : E 2 := (euclideanCoordinateEquiv 2) ![μ, ν]
  have hm : ‖m - 0‖ / Real.sqrt (1 : ℝ≥0) = Real.sqrt (μ ^ 2 + ν ^ 2) := by
    simp [m, EuclideanSpace.norm_eq, Fin.sum_univ_two, euclideanCoordinateEquiv]
  have hh := (gaussianTradeoff_le_coordinateGaussian (0 : E 2) m 1 (by norm_num) a ha).trans
    (testTradeoff_map _ _ (fun z : E 2 => (z 0, z 1)) (by fun_prop) a)
  rw [coordinateGaussian_map_pair, coordinateGaussian_map_pair, hm] at hh
  exact hh

/-- A Gaussian upper-tail test attains the exact affine testing bound. -/
theorem gaussian_testingAdvantage_add_tail (μ c : ℝ) (hμ : 0 < μ) :
    testingAdvantage (gaussianReal 0 1) (gaussianReal μ 1)
        (ENNReal.ofReal (Real.exp (μ*c - μ^2/2))) +
      ENNReal.ofReal (Real.exp (μ*c - μ^2/2)) * gaussianReal 0 1 (Ioi c) =
      gaussianReal μ 1 (Ioi c) := by
  let t := ENNReal.ofReal (Real.exp (μ*c - μ^2/2))
  have hac : gaussianReal μ 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous μ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
  have he : {x | t < (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) x} =ᵐ[gaussianReal 0 1] Ioi c := by
    filter_upwards [rnDeriv_gaussianReal_ratio μ 0 1 (by norm_num)] with x hx
    change (t < (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) x) ↔ c < x
    simp only [hx, NNReal.coe_one, sub_zero, div_one,
      zero_pow (by norm_num : 2 ≠ 0), zero_sub, mul_one, neg_div, t]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
    constructor <;> intro hh <;> nlinarith
  have hh := testingAdvantage_add_threshold (gaussianReal 0 1) (gaussianReal μ 1) hac t
    ENNReal.ofReal_ne_top
  rw [measure_congr he, measure_congr (hac he)] at hh
  exact hh

/-- All finite testing-advantage bounds recover the Gaussian trade-off order.
Absolute continuity handles the zero-significance endpoint explicitly. -/
theorem gaussianTradeoff_le_of_testingAdvantage_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (μ : ℝ) (hμ : 0 ≤ μ)
    (h : ∀ t : ℝ≥0∞, t ≠ ⊤ → testingAdvantage P Q t ≤
      testingAdvantage (gaussianReal 0 1) (gaussianReal μ 1) t)
    (a : ℝ≥0∞) (ha : a ≤ 1) : gaussianTradeoff μ a ≤ testTradeoff P Q a := by
  by_cases ha0 : a = 0
  · subst a
    rw [testTradeoff_zero_of_absolutelyContinuous P Q hQP]
    exact (gaussianTradeoff_le_one_sub μ 0 (by simp)).trans (by simp)
  by_cases ha1 : a = 1
  · subst a
    rw [gaussianTradeoff_one]
    exact bot_le
  by_cases hμ0 : μ = 0
  · subst μ
    have hs : testingAdvantage (gaussianReal 0 1) (gaussianReal 0 1) 1 = 0 := by
      apply le_antisymm _ bot_le
      apply iSup_le
      intro φ
      simp
    have hh := testTradeoff_le_of_testingAdvantage_le_of_test P Q
      (gaussianReal 0 1) (gaussianReal 0 1) (RandomizedTest.const a ha) 1
      (by simp [hs, RandomizedTest.rejection_const]) (h 1 ENNReal.one_ne_top)
    simpa only [RandomizedTest.rejection_const, gaussianTradeoff] using hh
  obtain ⟨c, hc⟩ := exists_standardGaussian_tail a (pos_iff_ne_zero.mpr ha0) (lt_of_le_of_ne ha ha1)
  let t := ENNReal.ofReal (Real.exp (μ*c - μ^2/2))
  have hh := testTradeoff_le_of_testingAdvantage_le_of_test P Q
    (gaussianReal 0 1) (gaussianReal μ 1) (RandomizedTest.indicator (Ioi c) measurableSet_Ioi) t
    (by simpa only [RandomizedTest.rejection_indicator] using
      gaussian_testingAdvantage_add_tail μ c (lt_of_le_of_ne hμ (Ne.symm hμ0)))
    (h t ENNReal.ofReal_ne_top)
  simpa only [RandomizedTest.rejection_indicator, hc, gaussianTradeoff] using hh

end FormalDP
end
