import FormalDP.Probability.MeanVariance
import FormalDP.PrivateStatistics.Mechanisms.BoundedRelease

/-!
# Coordinate moments of private empirical averages

The exact output law is a sample average plus independent Gaussian
noise. An optional zero-budget branch always transmits zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP

variable {p n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m v D ρ : ℝ} {f : X → E p}

theorem coordinateGaussian_meanVariance (v : ℝ≥0) (j : Fin p) :
    MeanVariance (coordinateGaussian (0 : E p) v) (fun y => y j) 0 v := by
  have h : MeanVariance (gaussianReal 0 v) id 0 v :=
    ⟨memLp_id_gaussianReal 2, by simp, variance_fun_id_gaussianReal.le⟩
  have hp := measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) j
  unfold coordinateGaussian
  apply MeanVariance.map _ (euclideanCoordinateEquiv p).measurable (by fun_prop)
  exact h.comp hp

/-- Sampling variance plus the privacy variance for the actual mechanism. -/
theorem boundedGaussianMean_moments (hf : Measurable f) (hn : 0 < n) (hρ : 0 < ρ)
    (j : Fin p) (h : MeanVariance μ (fun x => f x j) m v) :
    MeanVariance ((iidLaw μ n).bind (boundedGaussianMean f hf D n ρ).kernel)
      (fun z => z j) m (v / n + D^2 / (2 * (n : ℝ)^2 * ρ)) := by
  let V := Real.toNNReal (D^2 / (2 * (n : ℝ)^2 * ρ))
  have hs : MeanVariance (iidLaw μ n) (fun x => empiricalAverage f n x j) m (v / n) := by
    simpa only [iidLaw, empiricalAverage, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply] using
      h.average hn
  have ha := hs.add_prod (coordinateGaussian_meanVariance V j)
  rw [add_zero, show (V : ℝ) = _ from Real.coe_toNNReal _ (by positivity)] at ha
  change MeanVariance (iidOutputLaw (gaussianMechanism (empiricalAverage f n)
    (empiricalAverage_measurable f hf n) V) μ) _ _ _
  rw [iidOutputLaw_gaussianMechanism]
  apply MeanVariance.map _ ((empiricalAverage_measurable f hf n).comp measurable_fst
    |>.add measurable_snd) (by fun_prop)
  exact ha

def privateAverage (f : X → E p) (hf : Measurable f) (D : ℝ) (n : ℕ) (ρ : ℝ) :
    Mechanism X (E p) n :=
  if 0 < ρ then boundedGaussianMean f hf D n ρ
  else Mechanism.deterministic (fun _ => 0) measurable_const

theorem privateAverage_zcdp (hf : Measurable f) (hD : 0 ≤ D)
    (hd : DiameterLE f D) (n : ℕ) (hρ : 0 ≤ ρ) :
    IsZCDP (privateAverage f hf D n ρ) ρ := by
  unfold privateAverage
  split
  · exact boundedGaussianMean_isZCDP f hf hD hd n (by assumption)
  · intro x x' _ a
    rw [Mechanism.deterministic_apply, Mechanism.deterministic_apply, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (le_of_lt (lt_trans zero_lt_one a.property)) hρ)

/-- A zero weight discards a site completely, with no division by a
vanishing variance or privacy parameter. -/
theorem privateAverage_weighted (hf : Measurable f) (j : Fin p)
    (h : MeanVariance μ (fun x => f x j) m v) (w : ℝ)
    (hw : w = 0 ∨ (0 < n ∧ 0 < ρ ∧ w = (v / n + D^2 / (2 * (n : ℝ)^2 * ρ))⁻¹)) :
    MeanVariance ((iidLaw μ n).bind (privateAverage f hf D n ρ).kernel)
      (fun z => w * z j) (w * m) w := by
  rcases hw with rfl | ⟨hn,hρ,rfl⟩
  · simp only [zero_mul]
    exact MeanVariance.constant _ _
  · rw [privateAverage, ite_eq_left hρ]
    have hb := (boundedGaussianMean_moments (D := D) hf hn hρ j h).scale
      (v / n + D^2 / (2 * (n : ℝ)^2 * ρ))⁻¹
    have hi (x : ℝ) : x⁻¹^2 * x = x⁻¹ := by
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    rwa [hi] at hb

end FormalDP
end
