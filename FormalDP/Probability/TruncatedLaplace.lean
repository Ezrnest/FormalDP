import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Truncated Laplace probability laws

This file contains the one-dimensional bounded law used by the privacy
attainment constructions.  The parameters are the decay rate `κ` and the
support radius `L`; all normalization and positivity claims are made under
explicit hypotheses `0 < κ` and `0 < L`.  Privacy profile statements belong
to the privacy layer and are deliberately not bundled with this probability
law.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval

namespace FormalDP

/-- The unnormalized two-sided exponential weight. -/
def truncatedLaplaceWeight (κ x : ℝ) : ℝ := Real.exp (-κ * |x|)

/-- Normalizing constant for the weight truncated to `[-L,L]`. -/
def truncatedLaplaceNormalizer (κ L : ℝ) : ℝ :=
  κ / (2 * (1 - Real.exp (-κ * L)))

/-- The centered, symmetric truncated Laplace density on `[-L,L]`. -/
def truncatedLaplacePDF (κ L x : ℝ) : ℝ :=
  (Set.Icc (-L) L).indicator
    (fun x => truncatedLaplaceNormalizer κ L * truncatedLaplaceWeight κ x) x

/-- The probability law represented by `truncatedLaplacePDF`. -/
def truncatedLaplaceLaw (κ L : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (truncatedLaplacePDF κ L x))

theorem truncatedLaplaceWeight_measurable (κ : ℝ) :
    Measurable (truncatedLaplaceWeight κ) := by
  unfold truncatedLaplaceWeight
  fun_prop

theorem truncatedLaplacePDF_measurable (κ L : ℝ) :
    Measurable (truncatedLaplacePDF κ L) := by
  unfold truncatedLaplacePDF
  exact (truncatedLaplaceWeight_measurable κ).const_mul
    (truncatedLaplaceNormalizer κ L) |>.indicator measurableSet_Icc

theorem truncatedLaplacePDF_nonneg (κ L x : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    0 ≤ truncatedLaplacePDF κ L x := by
  unfold truncatedLaplacePDF
  by_cases hx : x ∈ Set.Icc (-L) L
  · simp only [Set.indicator_of_mem hx]
    unfold truncatedLaplaceNormalizer truncatedLaplaceWeight
    have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
      have hκL : 0 < κ * L := mul_pos hκ hL
      have : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    positivity
  · simp [Set.indicator, hx]

theorem truncatedLaplaceWeight_continuous (κ : ℝ) :
    Continuous (truncatedLaplaceWeight κ) := by
  unfold truncatedLaplaceWeight
  fun_prop

theorem truncatedLaplacePDF_integrable (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Integrable (truncatedLaplacePDF κ L) := by
  unfold truncatedLaplacePDF
  exact ((truncatedLaplaceWeight_continuous κ).const_mul
    (truncatedLaplaceNormalizer κ L)).integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma exp_neg_mul_abs_integral_Icc (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ in Set.Icc (-L) L, Real.exp (-κ * |x|)) =
      2 * (1 - Real.exp (-κ * L)) / κ := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hleft : (∫ x : ℝ in (-L)..0, Real.exp (-κ * |x|)) =
      (1 - Real.exp (-κ * L)) / κ := by
    have hraw : (∫ x : ℝ in (-L)..0, Real.exp (κ * x)) =
        (Real.exp (κ * 0) - Real.exp (κ * (-L))) / κ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Real.exp (κ * x) / κ)
        (f' := fun x : ℝ => Real.exp (κ * x))]
      · simp
        ring
      · intro x hx
        simpa [mul_comm, mul_left_comm, mul_assoc, hκ.ne'] using
          (((hasDerivAt_id x).const_mul κ).exp).div_const κ
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (κ * x))).intervalIntegrable _ _
    have habs : Set.EqOn (fun x : ℝ => Real.exp (-κ * |x|))
        (fun x : ℝ => Real.exp (κ * x)) (Set.uIcc (-L) 0) := by
      intro x hx
      change Real.exp (-κ * |x|) = Real.exp (κ * x)
      have hx0 : x ≤ 0 := by
        simpa [max_eq_right (show -L ≤ (0 : ℝ) by linarith)] using hx.2
      rw [abs_of_nonpos hx0]
      ring_nf
    rw [intervalIntegral.integral_congr habs, hraw]
    simp only [mul_zero, Real.exp_zero]
    rw [show κ * (-L) = -(κ * L) by ring]
    rw [show -(κ * L) = -κ * L by ring]
  have hright : (∫ x : ℝ in 0..L, Real.exp (-κ * |x|)) =
      (1 - Real.exp (-κ * L)) / κ := by
    have hraw : (∫ x : ℝ in 0..L, Real.exp (-κ * x)) =
        (1 - Real.exp (-κ * L)) / κ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => -Real.exp (-κ * x) / κ)
        (f' := fun x : ℝ => Real.exp (-κ * x))]
      · simp
        ring
      · intro x hx
        simpa [mul_comm, mul_left_comm, mul_assoc, hκ.ne'] using
          ((((hasDerivAt_id x).const_mul (-κ)).exp).const_mul (-1)).div_const κ
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-κ * x))).intervalIntegrable _ _
    have habs : Set.EqOn (fun x : ℝ => Real.exp (-κ * |x|))
        (fun x : ℝ => Real.exp (-κ * x)) (Set.uIcc 0 L) := by
      intro x hx
      change Real.exp (-κ * |x|) = Real.exp (-κ * x)
      have hx0 : 0 ≤ x := by
        simpa [min_eq_left (show (0 : ℝ) ≤ L by linarith)] using hx.1
      rw [abs_of_nonneg hx0]
    rw [intervalIntegral.integral_congr habs, hraw]
  calc
    (∫ x : ℝ in -L..L, Real.exp (-κ * |x|)) =
        (∫ x : ℝ in -L..0, Real.exp (-κ * |x|)) +
          ∫ x : ℝ in 0..L, Real.exp (-κ * |x|) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-κ * |x|))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-κ * |x|))).intervalIntegrable _ _)
    _ = 2 * (1 - Real.exp (-κ * L)) / κ := by rw [hleft, hright]; ring

private lemma trunc_raw_second_integral_pos (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ in 0..L, x ^ 2 * Real.exp (-κ * x)) =
      2 / κ ^ 3 - Real.exp (-κ * L) *
        (L ^ 2 / κ + 2 * L / κ ^ 2 + 2 / κ ^ 3) := by
  let F : ℝ → ℝ := fun x =>
    (-1 : ℝ) * ((x ^ 2 / κ + 2 * x / κ ^ 2 + 2 / κ ^ 3) * Real.exp (-κ * x))
  have hderiv : ∀ x : ℝ, HasDerivAt F (x ^ 2 * Real.exp (-κ * x)) x := by
    intro x
    have hp : HasDerivAt
        (fun y : ℝ => y ^ 2 / κ + 2 * y / κ ^ 2 + 2 / κ ^ 3)
        (2 * x / κ + 2 / κ ^ 2) x := by
      have hpow : HasDerivAt (fun y : ℝ => y ^ 2 / κ) (2 * x / κ) x := by
        convert! (hasDerivAt_pow 2 x).div_const κ using 1 <;> ring
      have hlin : HasDerivAt (fun y : ℝ => 2 * y / κ ^ 2) (2 / κ ^ 2) x := by
        convert! ((hasDerivAt_id x).const_mul 2).div_const (κ ^ 2) using 1 <;> ring
      have hconst : HasDerivAt (fun _y : ℝ => 2 / κ ^ 3) 0 x := hasDerivAt_const x _
      have hsum := (hpow.add hlin).add hconst
      convert! hsum using 1 <;> try { funext y; ring } <;> ring
    have he : HasDerivAt (fun y : ℝ => Real.exp (-κ * y))
        (Real.exp (-κ * x) * (-κ)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id x).const_mul (-κ)).exp
    have hn := (hp.mul he).const_mul (-1 : ℝ)
    convert! hn using 1 <;> try { funext y; dsimp [F]; ring } <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x : ℝ => x ^ 2 * Real.exp (-κ * x))]
  · dsimp [F]
    norm_num
    field_simp
    ring
  · intro x hx
    exact hderiv x
  · exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-κ * x))).intervalIntegrable _ _

private lemma exp_neg_mul_abs_sq_integral_Icc (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ in Set.Icc (-L) L, x ^ 2 * Real.exp (-κ * |x|)) =
      2 * (2 / κ ^ 3 - Real.exp (-κ * L) *
        (L ^ 2 / κ + 2 * L / κ ^ 2 + 2 / κ ^ 3)) := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hpos := trunc_raw_second_integral_pos κ L hκ hL
  have heven : (∫ x : ℝ in (-L)..0, x ^ 2 * Real.exp (-κ * |x|)) =
      ∫ x : ℝ in 0..L, x ^ 2 * Real.exp (-κ * |x|) := by
    let f : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-κ * |x|)
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := L)
    have hcomp' : (∫ x : ℝ in 0..L, f (-x)) = ∫ x : ℝ in -L..0, f x := by
      simpa using hcomp
    have hneg : (∫ x : ℝ in 0..L, f (-x)) = ∫ x : ℝ in 0..L, f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      simp [f, abs_neg]
    calc
      (∫ x : ℝ in -L..0, f x) = ∫ x : ℝ in 0..L, f (-x) := hcomp'.symm
      _ = ∫ x : ℝ in 0..L, f x := hneg
  have hright : (∫ x : ℝ in 0..L, x ^ 2 * Real.exp (-κ * |x|)) =
      2 / κ ^ 3 - Real.exp (-κ * L) *
        (L ^ 2 / κ + 2 * L / κ ^ 2 + 2 / κ ^ 3) := by
    apply (intervalIntegral.integral_congr ?_).trans hpos
    intro x hx
    have hx0 : 0 ≤ x := by
      simpa [min_eq_left (show (0 : ℝ) ≤ L by linarith)] using hx.1
    simp [abs_of_nonneg hx0]
  calc
    (∫ x : ℝ in -L..L, x ^ 2 * Real.exp (-κ * |x|)) =
        (∫ x : ℝ in -L..0, x ^ 2 * Real.exp (-κ * |x|)) +
          ∫ x : ℝ in 0..L, x ^ 2 * Real.exp (-κ * |x|) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-κ * |x|))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-κ * |x|))).intervalIntegrable _ _)
    _ = 2 * (2 / κ ^ 3 - Real.exp (-κ * L) *
        (L ^ 2 / κ + 2 * L / κ ^ 2 + 2 / κ ^ 3)) := by rw [heven, hright]; ring

end FormalDP

namespace FormalDP

private lemma truncatedLaplace_den_pos (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    0 < 2 * (1 - Real.exp (-κ * L)) := by
  have hκL : 0 < κ * L := mul_pos hκ hL
  have he : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  positivity

theorem truncatedLaplacePDF_integral (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ, truncatedLaplacePDF κ L x) = 1 := by
  unfold truncatedLaplacePDF
  rw [integral_indicator measurableSet_Icc]
  rw [integral_const_mul]
  have hweight := exp_neg_mul_abs_integral_Icc κ L hκ hL
  rw [show (∫ x : ℝ in Set.Icc (-L) L, truncatedLaplaceWeight κ x) =
      2 * (1 - Real.exp (-κ * L)) / κ by simpa [truncatedLaplaceWeight] using hweight]
  unfold truncatedLaplaceNormalizer
  have hden := truncatedLaplace_den_pos κ L hκ hL
  have hden' : 1 - Real.exp (-κ * L) ≠ 0 := by nlinarith [hden]
  have hden'' : 1 - Real.exp (-(κ * L)) ≠ 0 := by
    convert hden' using 1 <;> ring
  field_simp [hden.ne', hden', hden'']

end FormalDP


namespace FormalDP

theorem truncatedLaplacePDF_sq_integrable (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Integrable (fun x : ℝ => x ^ 2 * truncatedLaplacePDF κ L x) := by
  have hbase : IntegrableOn
      (fun x : ℝ => x ^ 2 * truncatedLaplaceNormalizer κ L *
        truncatedLaplaceWeight κ x) (Set.Icc (-L) L) := by
    have hc : ContinuousOn
        (fun x : ℝ => x ^ 2 * truncatedLaplaceNormalizer κ L *
          truncatedLaplaceWeight κ x) (Set.Icc (-L) L) := by
      exact ((continuous_id.continuousOn.pow 2).mul_const
        (truncatedLaplaceNormalizer κ L)).mul
        (truncatedLaplaceWeight_continuous κ).continuousOn
    exact hc.integrableOn_Icc
  have hindicator := hbase.integrable_indicator measurableSet_Icc
  refine hindicator.congr (Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ Set.Icc (-L) L
  · simp [truncatedLaplacePDF, hx]
    ring
  · simp [truncatedLaplacePDF, Set.indicator, hx]

end FormalDP

namespace FormalDP

theorem truncatedLaplacePDF_sq_integral (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ, x ^ 2 * truncatedLaplacePDF κ L x) =
      (2 - Real.exp (-κ * L) * ((κ * L) ^ 2 + 2 * (κ * L) + 2)) /
        (κ ^ 2 * (1 - Real.exp (-κ * L))) := by
  have hfun : (fun x : ℝ => x ^ 2 * truncatedLaplacePDF κ L x) =
      (Set.Icc (-L) L).indicator
        (fun x => x ^ 2 * truncatedLaplaceNormalizer κ L *
          truncatedLaplaceWeight κ x) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-L) L
    · simp [truncatedLaplacePDF, hx]
      ring
    · simp [truncatedLaplacePDF, Set.indicator, hx]
  rw [hfun, integral_indicator measurableSet_Icc]
  have hset : (∫ x : ℝ in Set.Icc (-L) L,
      x ^ 2 * truncatedLaplaceNormalizer κ L * truncatedLaplaceWeight κ x) =
      truncatedLaplaceNormalizer κ L *
        (∫ x : ℝ in Set.Icc (-L) L, x ^ 2 * Real.exp (-κ * |x|)) := by
    rw [show (fun x : ℝ => x ^ 2 * truncatedLaplaceNormalizer κ L *
        truncatedLaplaceWeight κ x) =
        (fun x : ℝ => truncatedLaplaceNormalizer κ L *
          (x ^ 2 * Real.exp (-κ * |x|))) by
      funext x
      simp only [truncatedLaplaceWeight]
      ring]
    rw [integral_const_mul]
  rw [hset, exp_neg_mul_abs_sq_integral_Icc κ L hκ hL]
  unfold truncatedLaplaceNormalizer
  have hden := truncatedLaplace_den_pos κ L hκ hL
  have hden' : 1 - Real.exp (-κ * L) ≠ 0 := by nlinarith [hden]
  have hden'' : 1 - Real.exp (-(κ * L)) ≠ 0 := by
    convert hden' using 1 <;> ring
  field_simp [hκ.ne', hden.ne', hden', hden'']

end FormalDP

namespace FormalDP

theorem truncatedLaplaceLaw_isProbability (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    IsProbabilityMeasure (truncatedLaplaceLaw κ L) where
  measure_univ := by
    rw [truncatedLaplaceLaw, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (truncatedLaplacePDF_integrable κ L hκ hL)
        (Eventually.of_forall (fun x => truncatedLaplacePDF_nonneg κ L x hκ hL)),
      truncatedLaplacePDF_integral κ L hκ hL]
    norm_num

end FormalDP

namespace FormalDP

theorem truncatedLaplaceLaw_ae_mem_Icc (κ L : ℝ) :
    ∀ᵐ x ∂truncatedLaplaceLaw κ L, x ∈ Set.Icc (-L) L := by
  rw [truncatedLaplaceLaw,
    ae_withDensity_iff (truncatedLaplacePDF_measurable κ L).ennreal_ofReal]
  filter_upwards [] with x
  intro hx
  by_contra hxm
  apply hx
  simp [truncatedLaplacePDF, hxm]

end FormalDP

namespace FormalDP

private lemma exp_neg_mul_abs_id_integral_Icc (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ in Set.Icc (-L) L, x * Real.exp (-κ * |x|)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  let f : ℝ → ℝ := fun x => x * Real.exp (-κ * |x|)
  have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := L)
  have hcomp' : (∫ x : ℝ in 0..L, f (-x)) = ∫ x : ℝ in -L..0, f x := by
    simpa using hcomp
  have hneg : (∫ x : ℝ in 0..L, f (-x)) = -∫ x : ℝ in 0..L, f x := by
    have hodd : (fun x : ℝ => f (-x)) = (fun x => -f x) := by
      funext x
      simp [f, abs_neg]
    rw [hodd, intervalIntegral.integral_neg]
  change (∫ x : ℝ in -L..L, f x) = 0
  calc
    (∫ x : ℝ in -L..L, f x) =
        (∫ x : ℝ in -L..0, f x) + ∫ x : ℝ in 0..L, f x := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous f).intervalIntegrable _ _)
        ((by fun_prop : Continuous f).intervalIntegrable _ _)
    _ = 0 := by
      rw [hcomp'.symm, hneg]
      ring

theorem truncatedLaplacePDF_integral_id (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ, x * truncatedLaplacePDF κ L x) = 0 := by
  have hfun : (fun x : ℝ => x * truncatedLaplacePDF κ L x) =
      (Set.Icc (-L) L).indicator
        (fun x => x * truncatedLaplaceNormalizer κ L *
          truncatedLaplaceWeight κ x) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-L) L
    · simp [truncatedLaplacePDF, hx]
      ring
    · simp [truncatedLaplacePDF, Set.indicator, hx]
  rw [hfun, integral_indicator measurableSet_Icc]
  have hset : (∫ x : ℝ in Set.Icc (-L) L,
      x * truncatedLaplaceNormalizer κ L * truncatedLaplaceWeight κ x) =
      truncatedLaplaceNormalizer κ L *
        (∫ x : ℝ in Set.Icc (-L) L, x * Real.exp (-κ * |x|)) := by
    rw [show (fun x : ℝ => x * truncatedLaplaceNormalizer κ L *
        truncatedLaplaceWeight κ x) =
        (fun x : ℝ => truncatedLaplaceNormalizer κ L *
          (x * Real.exp (-κ * |x|))) by
      funext x
      simp only [truncatedLaplaceWeight]
      ring]
    rw [integral_const_mul]
  rw [hset, exp_neg_mul_abs_id_integral_Icc κ L hκ hL]
  simp

end FormalDP

namespace FormalDP

theorem truncatedLaplacePDF_id_integrable (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Integrable (fun x : ℝ => x * truncatedLaplacePDF κ L x) := by
  have hbase : IntegrableOn
      (fun x : ℝ => x * truncatedLaplaceNormalizer κ L *
        truncatedLaplaceWeight κ x) (Set.Icc (-L) L) := by
    have hc : ContinuousOn
        (fun x : ℝ => x * truncatedLaplaceNormalizer κ L *
          truncatedLaplaceWeight κ x) (Set.Icc (-L) L) := by
      exact ((continuous_id.continuousOn.mul_const
        (truncatedLaplaceNormalizer κ L)).mul
        (truncatedLaplaceWeight_continuous κ).continuousOn)
    exact hc.integrableOn_Icc
  have hindicator := hbase.integrable_indicator measurableSet_Icc
  refine hindicator.congr (Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ Set.Icc (-L) L
  · simp [truncatedLaplacePDF, hx]
    ring
  · simp [truncatedLaplacePDF, Set.indicator, hx]

theorem truncatedLaplaceLaw_integrable_id (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Integrable (fun x : ℝ => x) (truncatedLaplaceLaw κ L) := by
  rw [truncatedLaplaceLaw]
  apply (integrable_withDensity_iff
    (truncatedLaplacePDF_measurable κ L).ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
  have hfun :
      (fun x : ℝ => x * (ENNReal.ofReal (truncatedLaplacePDF κ L x)).toReal) =
        (fun x : ℝ => x * truncatedLaplacePDF κ L x) := by
    funext x
    rw [ENNReal.toReal_ofReal (truncatedLaplacePDF_nonneg κ L x hκ hL)]
  rw [hfun]
  exact truncatedLaplacePDF_id_integrable κ L hκ hL

theorem truncatedLaplaceLaw_integrable_sq (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Integrable (fun x : ℝ => x ^ 2) (truncatedLaplaceLaw κ L) := by
  rw [truncatedLaplaceLaw]
  apply (integrable_withDensity_iff
    (truncatedLaplacePDF_measurable κ L).ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
  have hfun :
      (fun x : ℝ => x ^ 2 * (ENNReal.ofReal (truncatedLaplacePDF κ L x)).toReal) =
        (fun x : ℝ => x ^ 2 * truncatedLaplacePDF κ L x) := by
    funext x
    rw [ENNReal.toReal_ofReal (truncatedLaplacePDF_nonneg κ L x hκ hL)]
  rw [hfun]
  exact truncatedLaplacePDF_sq_integrable κ L hκ hL

theorem truncatedLaplaceLaw_integral_id (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ, x ∂truncatedLaplaceLaw κ L) = 0 := by
  rw [truncatedLaplaceLaw]
  have h := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
    ((truncatedLaplacePDF_measurable κ L).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) (fun x : ℝ => x)
  rw [h]
  have hfun :
      (fun x : ℝ => (ENNReal.ofReal (truncatedLaplacePDF κ L x)).toReal • x) =
        (fun x : ℝ => x * truncatedLaplacePDF κ L x) := by
    funext x
    simp only [smul_eq_mul,
      ENNReal.toReal_ofReal (truncatedLaplacePDF_nonneg κ L x hκ hL)]
    ring
  rw [hfun, truncatedLaplacePDF_integral_id κ L hκ hL]

/-- A nondegenerate truncated Laplace law has strictly positive second moment. -/
theorem truncatedLaplaceLaw_integral_sq_pos (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    0 < ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L := by
  letI := truncatedLaplaceLaw_isProbability κ L hκ hL
  haveI : NullSingletonClass (truncatedLaplaceLaw κ L) := by
    unfold truncatedLaplaceLaw
    infer_instance
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg x)
    (truncatedLaplaceLaw_integrable_sq κ L hκ hL)]
  have hs : Function.support (fun x : ℝ => x ^ 2) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp
  rw [hs, measure_compl (measurableSet_singleton 0) (by simp)]
  simp

theorem truncatedLaplaceLaw_integral_sq (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L) =
      (2 - Real.exp (-κ * L) * ((κ * L) ^ 2 + 2 * (κ * L) + 2)) /
        (κ ^ 2 * (1 - Real.exp (-κ * L))) := by
  rw [truncatedLaplaceLaw]
  have h := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
    ((truncatedLaplacePDF_measurable κ L).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) (fun x : ℝ => x ^ 2)
  rw [h]
  have hfun :
      (fun x : ℝ => (ENNReal.ofReal (truncatedLaplacePDF κ L x)).toReal • x ^ 2) =
        (fun x : ℝ => x ^ 2 * truncatedLaplacePDF κ L x) := by
    funext x
    simp only [smul_eq_mul,
      ENNReal.toReal_ofReal (truncatedLaplacePDF_nonneg κ L x hκ hL)]
    ring
  rw [hfun, truncatedLaplacePDF_sq_integral κ L hκ hL]

end FormalDP

namespace FormalDP

/-! ## Positive rescaling of the actual truncated Laplace law -/

/-- Positive scaling transports the truncated Laplace law to the correspondingly
rescaled rate and support.  This is an equality of the actual probability
measures, rather than only an integral identity. -/
theorem truncatedLaplaceLaw_map_mul
    {κ L c : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hc : 0 < c) :
    (truncatedLaplaceLaw κ L).map (fun x => c * x) =
      truncatedLaplaceLaw (κ / c) (c * L) := by
  have hκ' : 0 < κ / c := div_pos hκ hc
  have hL' : 0 < c * L := mul_pos hc hL
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun x => x / c
          invFun := fun z => c * z
          left_inv := by intro x; field_simp
          right_inv := by intro x; field_simp }
      measurable_toFun := by change Measurable (fun x : ℝ => x / c); fun_prop
      measurable_invFun := by change Measurable (fun x : ℝ => c * x); fun_prop }
  have he' (x : ℝ) : HasDerivAt e (c⁻¹) x := by
    change HasDerivAt (fun x : ℝ => x / c) (c⁻¹) x
    simpa [one_div] using (hasDerivAt_id x).div_const c
  apply Eq.symm
  rw [truncatedLaplaceLaw, truncatedLaplaceLaw,
    show (fun x : ℝ => c * x) = e.symm by rfl]
  ext A hA
  rw [e.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hA he'
    (Filter.Eventually.of_forall (fun x =>
      truncatedLaplacePDF_nonneg κ L x hκ hL))
    (truncatedLaplacePDF_integrable κ L hκ hL),
    withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal
      (truncatedLaplacePDF_integrable (κ / c) (c * L) hκ' hL').restrict
      (Filter.Eventually.of_forall (fun x =>
        truncatedLaplacePDF_nonneg (κ / c) (c * L) x hκ' hL'))]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change truncatedLaplacePDF (κ / c) (c * L) x =
      |c⁻¹| * truncatedLaplacePDF κ L (x / c)
    rw [abs_of_pos (inv_pos.mpr hc)]
    unfold truncatedLaplacePDF truncatedLaplaceNormalizer truncatedLaplaceWeight
    by_cases hx : x ∈ Set.Icc (-(c * L)) (c * L)
    · have hxc : x / c ∈ Set.Icc (-L) L := by
        constructor
        · apply (le_div_iff₀ hc).2
          simpa [mul_comm] using hx.1
        · apply (div_le_iff₀ hc).2
          simpa [mul_comm] using hx.2
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hxc]
      rw [abs_div, abs_of_pos hc]
      field_simp
    · have hxc : x / c ∉ Set.Icc (-L) L := by
        intro h
        rcases h with ⟨hlo, hhi⟩
        apply hx
        constructor
        · simpa [mul_comm] using (le_div_iff₀ hc).mp hlo
        · simpa [mul_comm] using (div_le_iff₀ hc).mp hhi
      simp [Set.indicator, hx, hxc]

end FormalDP
