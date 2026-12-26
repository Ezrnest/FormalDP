/-
Copyright (c) 2026
-/

import Mathlib.Probability.Distributions.Gaussian.Fernique
import FormalDP.Probability.MomentCompactness

/-!
# Small balls for centered Gaussian measures

This module records the support fact needed by the additive profile reductions:
a centered Gaussian probability measure on a separable complete normed real
vector space gives positive mass to every positive-radius ball at the origin.
The proof allows degenerate Gaussians.  It uses the product-measure rotation
identity from Fernique's theorem, rather than a full-support assumption.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology
open Metric Set TopologicalSpace

namespace FormalDP

private lemma exists_pos_measure_ball_of_pos_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} (hμ : μ ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∃ c : E, 0 < μ (ball c s) := by
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense E
  letI : Countable D := hDcount.to_subtype
  have hcover' : ⋃ c : E, ⋃ _ : c ∈ D, ball c s = (Set.univ : Set E) :=
    (Metric.dense_iff_iUnion_ball D).1 hDdense s hs
  have hcover : ⋃ c : D, ball (c : E) s = (Set.univ : Set E) := by
    simpa only [Set.iUnion_subtype] using hcover'
  obtain ⟨c, hc⟩ := exists_pos_measure_of_cover hcover hμ
  exact ⟨c, hc⟩

private lemma rotation_pi_div_four_first_ball_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z y : E} {s r : ℝ} (hrs : 2*s < r)
    (hx : x ∈ ball y s) (hz : z ∈ ball y s) :
    (ContinuousLinearMap.rotation (-(Real.pi / 4)) (x,z)).1 ∈ ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right]
  rw [ContinuousLinearMap.rotation_apply]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hxy : ‖x - y‖ < s := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hx)
  have hzy : ‖z - y‖ < s := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hz)
  have hdiff : ‖x - z‖ < 2*s := by
    calc
      ‖x - z‖ = ‖(x - y) - (z - y)‖ := by congr 1; abel
      _ ≤ ‖x-y‖ + ‖z-y‖ := norm_sub_le _ _
      _ < 2*s := by linarith
  have hcoef : Real.sqrt 2 / 2 ≤ (1 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change ‖((Real.sqrt 2 / 2 : ℝ) • x + (-(Real.sqrt 2 / 2 : ℝ)) • z)‖ < r
  calc
    ‖((Real.sqrt 2 / 2 : ℝ) • x + (-(Real.sqrt 2 / 2 : ℝ)) • z)‖
        = ‖(Real.sqrt 2 / 2 : ℝ) • (x-z)‖ := by
          simp [sub_eq_add_neg]
    _ = ‖Real.sqrt 2 / 2‖ * ‖x-z‖ := norm_smul _ _
    _ ≤ ‖x-z‖ := by
      calc
        ‖Real.sqrt 2 / 2‖ * ‖x-z‖ ≤ 1 * ‖x-z‖ := by
          apply mul_le_mul_of_nonneg_right
          simpa [Real.norm_eq_abs, abs_of_nonneg] using hcoef
          positivity
        _ = ‖x-z‖ := one_mul _
    _ < r := lt_of_lt_of_le hdiff (by linarith)

/-- A centered Gaussian on a separable complete normed real vector space assigns
positive mass to every open norm ball around the origin, including degenerate laws. -/
theorem centeredGaussian_normBall_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {μ : Measure E} [IsGaussian μ]
    (hμ : ∫ x : E, id x ∂μ = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball 0 r) := by
  have hμne : μ ≠ 0 := by
    intro hzero
    have hu := IsProbabilityMeasure.measure_univ (μ := μ)
    rw [hzero] at hu
    simp at hu
  let s : ℝ := r / 3
  have hs : 0 < s := by dsimp [s]; linarith
  obtain ⟨y, hy⟩ := exists_pos_measure_ball_of_pos_radius hμne hs
  have hsr : 2*s < r := by dsimp [s]; linarith
  let R : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (-(Real.pi / 4))
  let A : Set (E × E) := ball y s ×ˢ ball y s
  let B : Set (E × E) := ball 0 r ×ˢ (Set.univ : Set E)
  have hA : 0 < (μ.prod μ) A := by
    dsimp [A]
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (pos_iff_ne_zero.mp hy) (pos_iff_ne_zero.mp hy)
  have hAB : A ⊆ R ⁻¹' B := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    exact ⟨rotation_pi_div_four_first_ball_zero hsr hx hz, trivial⟩
  have hBmeas : MeasurableSet B := by
    dsimp [B]
    exact measurableSet_ball.prod MeasurableSet.univ
  have hmap : Measure.map R (μ.prod μ) = μ.prod μ := by
    dsimp [R]
    exact IsGaussian.map_rotation_eq_self hμ _
  have hpre : (μ.prod μ) (R ⁻¹' B) = (μ.prod μ) B := by
    rw [← Measure.map_apply R.measurable hBmeas, hmap]
  have hB : 0 < (μ.prod μ) B := by
    exact lt_of_lt_of_le hA (hpre ▸ measure_mono hAB)
  dsimp [B] at hB
  rw [Measure.prod_prod, IsProbabilityMeasure.measure_univ, mul_one] at hB
  exact hB

/-- A centered Gaussian also gives positive mass to every positive-radius
closed norm ball at the origin. -/
theorem centeredGaussian_closedNormBall_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {μ : Measure E} [IsGaussian μ]
    (hμ : ∫ x : E, id x ∂μ = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ {x : E | ‖x‖ ≤ r} := by
  apply lt_of_lt_of_le (centeredGaussian_normBall_pos hμ hr)
  apply measure_mono
  intro x hx
  have hx' : ‖x‖ < r := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  exact hx'.le

/-- Gaussian laws have a finite extended squared-norm moment. -/
theorem gaussian_normSecondMoment_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {μ : Measure E} [IsGaussian μ] :
    probabilityMeasureNormSecondMoment
        (⟨μ, inferInstance⟩ : ProbabilityMeasure E) ≠ ∞ := by
  unfold probabilityMeasureNormSecondMoment
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall (fun x : E => by positivity))).2
  exact (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow'

end FormalDP
