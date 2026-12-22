import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Jointly measurable conditional density excess for ordered privacy comparisons. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace FormalDP

variable {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated B Y]

/-- The normalized directed excess of two kernels, allowing the comparison
factor to depend on the input. Divide the positive part by the first density. -/
def kernelDefectWeight (K L : Kernel B Y) (a : B → ℝ≥0∞) (z : B × Y) : ℝ≥0∞ :=
  (K.rnDeriv (K + L) z.1 z.2 - a z.1 * L.rnDeriv (K + L) z.1 z.2) /
    K.rnDeriv (K + L) z.1 z.2

theorem kernelDefectWeight_measurable (K L : Kernel B Y) (a : B → ℝ≥0∞)
    (ha : Measurable a) : Measurable (kernelDefectWeight K L a) := by
  unfold kernelDefectWeight
  fun_prop

omit [MeasurableSpace.CountableOrCountablyGenerated B Y] in
private theorem left_absolutelyContinuous_sum (K L : Kernel B Y) (x : B) :
    K x ≪ (K + L) x :=
  Measure.AbsolutelyContinuous.rfl.add_right _

omit [MeasurableSpace.CountableOrCountablyGenerated B Y] in
private theorem right_absolutelyContinuous_sum (K L : Kernel B Y) (x : B) :
    L x ≪ (K + L) x := by
  rw [Kernel.add_apply, add_comm]
  exact Measure.AbsolutelyContinuous.rfl.add_right _

theorem kernelDefectWeight_le_one (K L : Kernel B Y) (a : B → ℝ≥0∞) (z : B × Y) :
    kernelDefectWeight K L a z ≤ 1 := by
  unfold kernelDefectWeight
  let p := K.rnDeriv (K + L) z.1 z.2
  let q := L.rnDeriv (K + L) z.1 z.2
  change (p - a z.1 * q) / p ≤ 1
  calc
    _ ≤ p / p := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left tsub_le_self _
    _ ≤ 1 := ENNReal.div_self_le_one

private theorem kernelDefectWeight_density (K L : Kernel B Y) [IsFiniteKernel K] [IsFiniteKernel L]
    (a : B → ℝ≥0∞) (x : B) :
    (fun y => K.rnDeriv (K + L) x y * kernelDefectWeight K L a (x, y)) =ᵐ[(K + L) x]
      fun y => K.rnDeriv (K + L) x y - a x * L.rnDeriv (K + L) x y := by
  filter_upwards [Kernel.rnDeriv_ne_top K (K + L) (a := x)] with y htop
  unfold kernelDefectWeight
  apply ENNReal.mul_div_cancel' _ (fun h => (htop h).elim)
  intro h
  change K.rnDeriv (K + L) x y = 0 at h
  simp [h]

private theorem lintegral_kernel_rnDeriv_mul (K H : Kernel B Y) [IsFiniteKernel K]
    [IsFiniteKernel H] (x : B) (hKH : K x ≪ H x) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, K.rnDeriv H x y * f y ∂H x) = ∫⁻ y, f y ∂K x := by
  rw [← lintegral_rnDeriv_mul hKH hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := H) (a := x)] with y hy
  rw [hy]

/-- Event-wise comparison of the two conditional laws bounds the conditional
mass of the normalized excess by the same additive allowance. -/
theorem kernelDefectWeight_lintegral_le (K L : Kernel B Y) [IsFiniteKernel K] [IsFiniteKernel L]
    (a b : B → ℝ≥0∞) (ha : Measurable a) (x : B) (hax : a x ≠ ⊤)
    (hDP : ∀ A : Set Y, MeasurableSet A → K x A ≤ a x * L x A + b x) :
    (∫⁻ y, kernelDefectWeight K L a (x, y) ∂K x) ≤ b x := by
  let R := (K + L) x
  let p := K.rnDeriv (K + L) x
  let q := L.rnDeriv (K + L) x
  let A := {y | a x * q y < p y}
  have hp : Measurable p := (Kernel.measurable_rnDeriv K (K + L)).comp measurable_prodMk_left
  have hq : Measurable q := (Kernel.measurable_rnDeriv L (K + L)).comp measurable_prodMk_left
  have hA : MeasurableSet A := measurableSet_lt (measurable_const.mul hq) hp
  have hs : Function.support (fun y => p y - a x * q y) ⊆ A := by
    intro y hy
    by_contra h
    exact hy (tsub_eq_zero_of_le (not_lt.mp h))
  have hi₁ : (∫⁻ y in A, p y ∂R) = K x A := by
    rw [← Measure.setLIntegral_rnDeriv (left_absolutelyContinuous_sum K L x) A]
    exact lintegral_congr_ae
      (ae_restrict_of_ae (Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := K + L) (a := x)))
  have hi₂ : (∫⁻ y in A, a x * q y ∂R) = a x * L x A := by
    rw [lintegral_const_mul _ hq, ← Measure.setLIntegral_rnDeriv (right_absolutelyContinuous_sum K L x) A]
    congr 1
    exact lintegral_congr_ae
      (ae_restrict_of_ae (Kernel.rnDeriv_eq_rnDeriv_measure (κ := L) (η := K + L) (a := x)))
  have hfinite : (∫⁻ y in A, a x * q y ∂R) ≠ ⊤ := by
    rw [hi₂]
    exact ENNReal.mul_ne_top hax (measure_ne_top _ _)
  rw [← lintegral_kernel_rnDeriv_mul K (K + L) x (left_absolutelyContinuous_sum K L x)
    (fun y => kernelDefectWeight K L a (x, y))
    ((kernelDefectWeight_measurable K L a ha).comp measurable_prodMk_left)]
  rw [lintegral_congr_ae (kernelDefectWeight_density K L a x)]
  change (∫⁻ y, p y - a x * q y ∂R) ≤ b x
  rw [← setLIntegral_eq_of_support_subset hs,
    lintegral_sub (measurable_const.mul hq) hfinite ?_, hi₁, hi₂]
  · exact tsub_le_iff_right.mpr (by simpa [add_comm] using hDP A hA)
  · filter_upwards [ae_restrict_mem hA] with y hy
    exact le_of_lt hy

/-- The density weight carries the full positive excess for every nonnegative
test, so it can be applied to unbounded nonnegative scores by a single inequality. -/
theorem lintegral_le_mul_add_kernelDefectWeight (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a : B → ℝ≥0∞) (ha : Measurable a) (x : B)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂K x) ≤ a x * (∫⁻ y, f y ∂L x) +
      (∫⁻ y, kernelDefectWeight K L a (x, y) * f y ∂K x) := by
  let R := (K + L) x
  let p := K.rnDeriv (K + L) x
  let q := L.rnDeriv (K + L) x
  let W := fun y => kernelDefectWeight K L a (x, y)
  have hp : Measurable p := (Kernel.measurable_rnDeriv K (K + L)).comp measurable_prodMk_left
  have hq : Measurable q := (Kernel.measurable_rnDeriv L (K + L)).comp measurable_prodMk_left
  have hW : Measurable W := (kernelDefectWeight_measurable K L a ha).comp measurable_prodMk_left
  rw [← lintegral_kernel_rnDeriv_mul L (K + L) x
    (right_absolutelyContinuous_sum K L x) f hf,
    ← lintegral_kernel_rnDeriv_mul K (K + L) x
      (left_absolutelyContinuous_sum K L x) (fun y => W y * f y) (hW.mul hf),
    ← lintegral_kernel_rnDeriv_mul K (K + L) x (left_absolutelyContinuous_sum K L x) f hf]
  change (∫⁻ y, p y * f y ∂R) ≤ a x * (∫⁻ y, q y * f y ∂R) + ∫⁻ y, p y * (W y * f y) ∂R
  rw [← lintegral_const_mul _ (hq.mul hf),
    ← lintegral_add_left ((measurable_const.mul (hq.mul hf)))]
  apply lintegral_mono_ae
  filter_upwards [kernelDefectWeight_density K L a x] with y hy
  change p y * W y = p y - a x * q y at hy
  rw [← mul_assoc, ← mul_assoc, hy, ← add_mul]
  apply mul_le_mul_left
  exact le_add_tsub

/-- Any weight depending on the common input may be inserted in the mass
bound, including an input event indicator or a squared operator norm. -/
theorem kernelDefectWeight_compProd_lintegral_le (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a b : B → ℝ≥0∞) (ha : Measurable a)
    (hax : ∀ x, a x ≠ ⊤) (hDP : ∀ x (A : Set Y), MeasurableSet A → K x A ≤ a x * L x A + b x)
    (μ : Measure B) [SFinite μ] (g : B → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z.1 * kernelDefectWeight K L a z ∂(μ ⊗ₘ K)) ≤ ∫⁻ x, g x * b x ∂μ := by
  have hm : Measurable (fun z : B × Y => g z.1 * kernelDefectWeight K L a z) :=
    (hg.comp measurable_fst).mul (kernelDefectWeight_measurable K L a ha)
  rw [Measure.lintegral_compProd (μ := μ) (κ := K) hm]
  apply lintegral_mono
  intro x
  change (∫⁻ y, g x * kernelDefectWeight K L a (x, y) ∂K x) ≤ g x * b x
  have hm' : Measurable (fun y => kernelDefectWeight K L a (x, y)) :=
    (kernelDefectWeight_measurable K L a ha).comp measurable_prodMk_left
  rw [lintegral_const_mul _ hm']
  exact mul_le_mul_right (kernelDefectWeight_lintegral_le K L a b ha x (hax x) (hDP x)) _

private theorem integral_mul_defectWeight_integrable (K L : Kernel B Y)
    (c : B → ℝ≥0∞) (hc : Measurable c) (x : B) (f : Y → ℝ) (hf : Measurable f)
    (hi : Integrable f (K x)) :
    Integrable (fun y => (kernelDefectWeight K L c (x, y)).toReal * f y) (K x) := by
  let W := fun y => kernelDefectWeight K L c (x, y)
  have hW : Measurable W := (kernelDefectWeight_measurable K L c hc).comp measurable_prodMk_left
  refine hi.norm.mono' (hW.ennreal_toReal.mul hf).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  change ‖(W y).toReal * f y‖ ≤ ‖f y‖
  have hW1 : (W y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (kernelDefectWeight_le_one K L c (x, y))
  rw [norm_mul, Real.norm_eq_abs (W y).toReal, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_mul_of_nonneg_right hW1 (norm_nonneg _)).trans_eq (one_mul _)

private theorem integral_le_mul_add_kernelDefectWeight_of_nonneg (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a : B → ℝ) (ha : Measurable a) (x : B)
    (hax : 0 ≤ a x) (f : Y → ℝ) (hf : Measurable f) (hfn : ∀ y, 0 ≤ f y)
    (hIfK : Integrable f (K x)) (hIfL : Integrable f (L x)) :
    (∫ y, f y ∂K x) ≤ a x * (∫ y, f y ∂L x) +
      ∫ y, (kernelDefectWeight K L (fun t => ENNReal.ofReal (a t)) (x, y)).toReal * f y ∂K x := by
  let c := fun t => ENNReal.ofReal (a t)
  let W := fun y => kernelDefectWeight K L c (x, y)
  have hWt (y : Y) : W y ≠ ⊤ :=
    ne_of_lt ((kernelDefectWeight_le_one K L c (x, y)).trans_lt ENNReal.one_lt_top)
  have hWf : Integrable (fun y => (W y).toReal * f y) (K x) :=
    integral_mul_defectWeight_integrable K L c ha.ennreal_ofReal x f hf hIfK
  have hWe (y : Y) : W y * ENNReal.ofReal (f y) = ENNReal.ofReal ((W y).toReal * f y) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hWt y)]
  have h := lintegral_le_mul_add_kernelDefectWeight K L c ha.ennreal_ofReal x _ hf.ennreal_ofReal
  change (∫⁻ y, ENNReal.ofReal (f y) ∂K x) ≤ ENNReal.ofReal (a x) *
    (∫⁻ y, ENNReal.ofReal (f y) ∂L x) + ∫⁻ y, W y * ENNReal.ofReal (f y) ∂K x at h
  have hWnon (y : Y) : 0 ≤ (W y).toReal * f y := mul_nonneg ENNReal.toReal_nonneg (hfn y)
  simp_rw [hWe] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hIfK (Filter.Eventually.of_forall hfn),
    ← ofReal_integral_eq_lintegral_ofReal hIfL (Filter.Eventually.of_forall hfn),
    ← ofReal_integral_eq_lintegral_ofReal hWf (Filter.Eventually.of_forall hWnon),
    ← ENNReal.ofReal_mul hax, ← ENNReal.ofReal_add
      (mul_nonneg hax (integral_nonneg hfn)) (integral_nonneg hWnon)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg hax (integral_nonneg hfn)) (integral_nonneg hWnon))).mp h

/-- Forward and reverse conditional excesses control the signed difference.
The multiplicative term uses only the absolute score under the comparison law. -/
theorem kernelDefectWeight_signed_integral_sub_le (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a : B → ℝ) (ha : Measurable a) (x : B)
    (hax : 1 ≤ a x) (f : Y → ℝ) (hf : Measurable f)
    (hIfK : Integrable f (K x)) (hIfL : Integrable f (L x)) :
    (∫ y, f y ∂K x) - (∫ y, f y ∂L x) ≤
      (a x - 1) * (∫ y, |f y| ∂L x) +
        (∫ y, (kernelDefectWeight K L (fun t => ENNReal.ofReal (a t)) (x, y)).toReal * max 0 (f y) ∂K x) +
        (∫ y, (kernelDefectWeight L K (fun t => ENNReal.ofReal (a t)) (x, y)).toReal * max 0 (-f y) ∂L x) := by
  let P := fun y => max 0 (f y)
  let N := fun y => max 0 (-f y)
  let c := fun t => ENNReal.ofReal (a t)
  let WK := fun y => (kernelDefectWeight K L c (x, y)).toReal
  let WL := fun y => (kernelDefectWeight L K c (x, y)).toReal
  have hPm : Measurable P := measurable_const.max hf
  have hNm : Measurable N := measurable_const.max hf.neg
  have hP₀ (y : Y) : 0 ≤ P y := le_max_left _ _
  have hN₀ (y : Y) : 0 ≤ N y := le_max_left _ _
  have hI {μ : Measure Y} (hi : Integrable f μ) : Integrable P μ ∧ Integrable N μ := by
    refine ⟨hi.norm.mono' hPm.aestronglyMeasurable ?_, hi.norm.mono' hNm.aestronglyMeasurable ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (hP₀ y), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (le_abs_self _)
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (hN₀ y), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (neg_le_abs _)
  have hPK := (hI hIfK).1
  have hPL := (hI hIfL).1
  have hNK := (hI hIfK).2
  have hNL := (hI hIfL).2
  have hDP := integral_le_mul_add_kernelDefectWeight_of_nonneg K L a ha x
    (zero_le_one.trans hax) P hPm hP₀ hPK hPL
  have hDN := integral_le_mul_add_kernelDefectWeight_of_nonneg L K a ha x
    (zero_le_one.trans hax) N hNm hN₀ hNL hNK
  change (∫ y, P y ∂K x) ≤ a x * (∫ y, P y ∂L x) + ∫ y, WK y * P y ∂K x at hDP
  change (∫ y, N y ∂L x) ≤ a x * (∫ y, N y ∂K x) + ∫ y, WL y * N y ∂L x at hDN
  have hn : (∫ y, N y ∂L x) - (∫ y, N y ∂K x) ≤
      (a x - 1) * (∫ y, N y ∂L x) + ∫ y, WL y * N y ∂L x := by
    by_cases h : (∫ y, N y ∂K x) ≤ (∫ y, N y ∂L x)
    · linarith only [hDN, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hax)]
    · exact (sub_nonpos.mpr (le_of_not_ge h)).trans
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hax) (integral_nonneg hN₀))
          (integral_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hN₀ y)))
  have he (y : Y) : f y = P y - N y := by
    by_cases h : 0 ≤ f y
    · simp [P, N, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [P, N, max_eq_left (le_of_not_ge h), max_eq_right (by linarith : 0 ≤ -f y)]
  have habs (y : Y) : |f y| = P y + N y := by
    by_cases h : 0 ≤ f y
    · simp [P, N, abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [P, N, abs_of_neg (lt_of_not_ge h), max_eq_left (le_of_not_ge h),
        max_eq_right (by linarith : 0 ≤ -f y)]
  have hfK : (∫ y, f y ∂K x) = (∫ y, P y ∂K x) - ∫ y, N y ∂K x := by
    calc
      _ = ∫ y, P y - N y ∂K x := integral_congr_ae (Filter.Eventually.of_forall he)
      _ = _ := integral_sub hPK hNK
  have hfL : (∫ y, f y ∂L x) = (∫ y, P y ∂L x) - ∫ y, N y ∂L x := by
    calc
      _ = ∫ y, P y - N y ∂L x := integral_congr_ae (Filter.Eventually.of_forall he)
      _ = _ := integral_sub hPL hNL
  have hfA : (∫ y, |f y| ∂L x) = (∫ y, P y ∂L x) + ∫ y, N y ∂L x := by
    calc
      _ = ∫ y, P y + N y ∂L x := integral_congr_ae (Filter.Eventually.of_forall habs)
      _ = _ := integral_add hPL hNL
  rw [hfK, hfL, hfA]
  change _ ≤ _ + (∫ y, WK y * P y ∂K x) + ∫ y, WL y * N y ∂L x
  linarith only [hDP, hn]

/-- A single directed defect contribution is at most the square root of its
average allowance times the square root of the score's second moment. -/
theorem kernelDefectWeight_compProd_lintegral_mul_le (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a b : B → ℝ≥0∞) (ha : Measurable a)
    (hat : ∀ x, a x ≠ ⊤) (hDP : ∀ x A, MeasurableSet A → K x A ≤ a x * L x A + b x)
    (μ : Measure B) [SFinite μ] (f : B × Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, kernelDefectWeight K L a z * f z ∂(μ ⊗ₘ K)) ≤
      (∫⁻ x, b x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ z, f z ^ (2 : ℕ) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) := by
  let W := kernelDefectWeight K L a
  have hW := kernelDefectWeight_measurable K L a ha
  have hWm : (∫⁻ z, W z ∂(μ ⊗ₘ K)) ≤ ∫⁻ x, b x ∂μ := by
    simpa only [one_mul] using kernelDefectWeight_compProd_lintegral_le K L a b ha hat hDP μ
      (fun _ => 1) measurable_const
  have hWs : (∫⁻ z, W z ^ (2 : ℕ) ∂(μ ⊗ₘ K)) ≤ ∫⁻ x, b x ∂μ := by
    refine (lintegral_mono fun z => ?_).trans hWm
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_right (kernelDefectWeight_le_one K L a z) (W z)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ ⊗ₘ K) Real.HolderConjugate.two_two
    hW.aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hWs (by norm_num)) _)

/-- A weighted one-sided kernel comparison. The input weight remains inside
the second moment of the allowance, which permits a random group size. -/
theorem lintegral_compProd_weighted_le_of_conditionalDefect (K L : Kernel B Y)
    [IsFiniteKernel K] [IsFiniteKernel L] (a b : B → ℝ≥0∞) (ha : Measurable a)
    (hat : ∀ x, a x ≠ ⊤) (hDP : ∀ x A, MeasurableSet A → K x A ≤ a x * L x A + b x)
    (μ : Measure B) [SFinite μ] (g : B → ℝ≥0∞) (hg : Measurable g)
    (w V : B × Y → ℝ≥0∞) (hw : Measurable w) (hw1 : ∀ z, w z ≤ 1) (hV : Measurable V) :
    (∫⁻ z, g z.1 * w z * V z ∂(μ ⊗ₘ K)) ≤
      (∫⁻ z, a z.1 * (g z.1 * w z * V z) ∂(μ ⊗ₘ L)) +
      (∫⁻ x, g x ^ 2 * b x ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, V z ^ (2 : ℕ) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) := by
  let W := kernelDefectWeight K L a
  let F : B × Y → ℝ≥0∞ := fun z => g z.1 * w z * V z
  have hW : Measurable W := kernelDefectWeight_measurable K L a ha
  have hF : Measurable F := ((hg.comp measurable_fst).mul hw).mul hV
  have hAF : Measurable (fun z : B × Y => a z.1 * F z) :=
    (ha.comp measurable_fst).mul hF
  have hC : (∫⁻ z, F z ∂(μ ⊗ₘ K)) ≤
      (∫⁻ z, a z.1 * F z ∂(μ ⊗ₘ L)) + (∫⁻ z, W z * F z ∂(μ ⊗ₘ K)) := by
    rw [Measure.lintegral_compProd hF,
      Measure.lintegral_compProd hAF, Measure.lintegral_compProd (hW.mul hF),
      ← lintegral_add_left (hAF.lintegral_kernel_prod_right' (κ := L))]
    apply lintegral_mono
    intro x
    have hf : Measurable (fun y => F (x, y)) := hF.comp measurable_prodMk_left
    change (∫⁻ y, F (x,y) ∂K x) ≤
      (∫⁻ y, a x * F (x,y) ∂L x) + (∫⁻ y, W (x,y) * F (x,y) ∂K x)
    rw [lintegral_const_mul _ hf]
    exact lintegral_le_mul_add_kernelDefectWeight K L a ha x _ hf
  refine hC.trans (add_le_add le_rfl ?_)
  let v : B × Y → ℝ≥0∞ := fun z => g z.1 * W z
  have hv : Measurable v := (hg.comp measurable_fst).mul hW
  have hW1 (z : B × Y) : W z ≤ 1 := kernelDefectWeight_le_one K L a z
  have hmass : (∫⁻ z, v z ^ (2 : ℕ) ∂(μ ⊗ₘ K)) ≤ ∫⁻ x, g x ^ (2 : ℕ) * b x ∂μ := by
    refine (lintegral_mono fun z => ?_).trans
      (kernelDefectWeight_compProd_lintegral_le K L a b ha hat hDP μ (fun x => g x ^ (2 : ℕ))
        (hg.pow_const 2))
    simp only [v, mul_pow]
    apply mul_le_mul_right
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_right (hW1 z) (W z)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ ⊗ₘ K) Real.HolderConjugate.two_two
    hv.aemeasurable hV.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  refine (lintegral_mono fun z => ?_).trans (h.trans ?_)
  · calc
      W z * F z = v z * (w z * V z) := by dsimp [F, v]; ring
      _ ≤ v z * V z := mul_le_mul_right (by simpa only [one_mul] using mul_le_mul_left (hw1 z) (V z)) _
  · exact mul_le_mul_left (ENNReal.rpow_le_rpow hmass (by norm_num : 0 ≤ (1 / 2 : ℝ))) _

omit [MeasurableSpace.CountableOrCountablyGenerated B Y] in
private theorem conditional_integral_integrable (μ : Measure B) [SFinite μ]
    (K : Kernel B Y) [IsSFiniteKernel K] {F : B × Y → ℝ} (hF : Integrable F (μ ⊗ₘ K)) :
    Integrable (fun x => ∫ y, F (x, y) ∂K x) μ := by
  have hF' : Integrable F (((Kernel.const Unit μ) ⊗ₖ Kernel.prodMkLeft Unit K) ()) := hF
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hF'.integral_compProd

private theorem kernelDefectWeight_compProd_mul_integrable (μ : Measure B) [SFinite μ]
    (K L : Kernel B Y) [IsSFiniteKernel K] (c : B → ℝ≥0∞) (hc : Measurable c)
    (F : B × Y → ℝ) (hFm : Measurable F) (hF : Integrable F (μ ⊗ₘ K)) :
    Integrable (fun z => (kernelDefectWeight K L c z).toReal * F z) (μ ⊗ₘ K) := by
  let W := kernelDefectWeight K L c
  have hW := kernelDefectWeight_measurable K L c hc
  refine hF.norm.mono' (hW.ennreal_toReal.mul hFm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  change ‖(W z).toReal * F z‖ ≤ ‖F z‖
  have hW1 : (W z).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (kernelDefectWeight_le_one K L c z)
  rw [norm_mul, Real.norm_eq_abs (W z).toReal, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_mul_of_nonneg_right hW1 (norm_nonneg _)).trans_eq (one_mul _)

/-- Integrating the conditional signed comparison gives both density-excess
terms for the same joint input-output experiment. -/
theorem kernelDefectWeight_compProd_signed_integral_sub_le (μ : Measure B) [SFinite μ]
    (K L : Kernel B Y) [IsFiniteKernel K] [IsFiniteKernel L] (a : ℝ) (ha : 1 ≤ a)
    (f : B × Y → ℝ) (hf : Measurable f) (hIfK : Integrable f (μ ⊗ₘ K))
    (hIfL : Integrable f (μ ⊗ₘ L)) :
    (∫ z, f z ∂(μ ⊗ₘ K)) - (∫ z, f z ∂(μ ⊗ₘ L)) ≤
      (a - 1) * (∫ z, |f z| ∂(μ ⊗ₘ L)) +
        (∫ z, (kernelDefectWeight K L (fun _ => ENNReal.ofReal a) z).toReal * max 0 (f z) ∂(μ ⊗ₘ K)) +
        (∫ z, (kernelDefectWeight L K (fun _ => ENNReal.ofReal a) z).toReal * max 0 (-f z) ∂(μ ⊗ₘ L)) := by
  let A := fun z => |f z|
  let P := fun z => max 0 (f z)
  let N := fun z => max 0 (-f z)
  let c := fun _ : B => ENNReal.ofReal a
  let F := fun z => (kernelDefectWeight K L c z).toReal * P z
  let G := fun z => (kernelDefectWeight L K c z).toReal * N z
  have hAi : Integrable A (μ ⊗ₘ L) := by simpa only [A, Real.norm_eq_abs] using hIfL.norm
  have hPm : Measurable P := measurable_const.max hf
  have hNm : Measurable N := measurable_const.max hf.neg
  have hPi : Integrable P (μ ⊗ₘ K) := by
    refine hIfK.norm.mono' hPm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ P z), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hNi : Integrable N (μ ⊗ₘ L) := by
    refine hIfL.norm.mono' hNm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ N z), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (neg_le_abs _)
  have hFi : Integrable F (μ ⊗ₘ K) :=
    kernelDefectWeight_compProd_mul_integrable μ K L c measurable_const P hPm hPi
  have hGi : Integrable G (μ ⊗ₘ L) :=
    kernelDefectWeight_compProd_mul_integrable μ L K c measurable_const N hNm hNi
  have hiK := (Measure.integrable_compProd_iff hIfK.aestronglyMeasurable).mp hIfK
  have hiL := (Measure.integrable_compProd_iff hIfL.aestronglyMeasurable).mp hIfL
  have hPoint : (fun x => (∫ y, f (x, y) ∂K x) - ∫ y, f (x, y) ∂L x) ≤ᵐ[μ]
      fun x => (a - 1) * (∫ y, A (x, y) ∂L x) + (∫ y, F (x, y) ∂K x) +
        ∫ y, G (x, y) ∂L x := by
    filter_upwards [hiK.1, hiL.1] with x hK hL
    exact kernelDefectWeight_signed_integral_sub_le K L (fun _ => a) measurable_const x ha
      (fun y => f (x, y)) (hf.comp measurable_prodMk_left) hK hL
  have hIL := conditional_integral_integrable μ L hIfL
  have hIK := conditional_integral_integrable μ K hIfK
  have hIA := (conditional_integral_integrable μ L hAi).const_mul (a - 1)
  have hIF := conditional_integral_integrable μ K hFi
  have hIG := conditional_integral_integrable μ L hGi
  have h := integral_mono_ae (hIK.sub hIL) ((hIA.add hIF).add hIG) hPoint
  change (∫ x, (∫ y, f (x, y) ∂K x) - (∫ y, f (x, y) ∂L x) ∂μ) ≤
    ∫ x, (a - 1) * (∫ y, A (x, y) ∂L x) + (∫ y, F (x, y) ∂K x) +
      (∫ y, G (x, y) ∂L x) ∂μ at h
  have hIadd := hIA.add hIF
  change Integrable (fun x => (a - 1) * (∫ y, A (x, y) ∂L x) + (∫ y, F (x, y) ∂K x)) μ at hIadd
  rw [integral_sub hIK hIL, integral_add hIadd hIG, integral_add hIA hIF,
    integral_const_mul, ← Measure.integral_compProd hIfK, ← Measure.integral_compProd hIfL,
    ← Measure.integral_compProd hAi, ← Measure.integral_compProd hFi,
    ← Measure.integral_compProd hGi] at h
  exact h

end FormalDP
