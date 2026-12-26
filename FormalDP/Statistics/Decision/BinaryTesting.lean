import FormalDP.Probability.BinaryTesting

/-!
# Squared loss for a measurable readout of a binary experiment
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal
namespace FormalDP.BinaryTesting
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

private theorem squared_event_le (P : Measure Y) (g : Y → ℝ) (a b : ℝ)
    {s : Set Y} (hs : MeasurableSet s) (h : ∀ y ∈ s, (g y - b)^2 ≤ (g y - a)^2) :
    ENNReal.ofReal ((a - b)^2 / 4) * P s ≤ ∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂P := by
  rw [← lintegral_indicator_const hs]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [h y hy, sq_nonneg (2 * g y - a - b)]
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

/-- The closer of the two targets defines a test. No moment assumption is needed. -/
theorem twoPoint_squared_sum {P Q : Measure Y} (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 / 4) * testingError P Q ≤
      (∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂P) + ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂Q := by
  let s := {y | (g y - a)^2 ≤ (g y - b)^2}
  have hs : MeasurableSet s :=
    measurableSet_le ((hg.sub_const a).pow_const 2) ((hg.sub_const b).pow_const 2)
  refine (mul_le_mul_right (testingError_le P Q hs) _).trans ?_
  rw [mul_add]
  have hQ := squared_event_le Q g b a hs (fun _ hy => hy)
  rw [sub_sq_comm b a] at hQ
  exact add_le_add (squared_event_le P g a b hs.compl (fun _ hy => le_of_not_ge hy)) hQ

/-- The two hypotheses carry equal prior mass. -/
theorem twoPoint_squared {P Q : Measure Y} (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 / 8) * testingError P Q ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂P) + ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂Q) := by
  have h : ENNReal.ofReal ((a - b)^2 / 8) = (1 / 2 : ℝ≥0∞) *
      ENNReal.ofReal ((a - b)^2 / 4) := by
    rw [show (a - b)^2 / 8 = (1 / 2 : ℝ) * ((a - b)^2 / 4) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [ENNReal.ofReal_div_of_pos zero_lt_two]
  rw [h, mul_assoc]
  exact mul_le_mul_right (twoPoint_squared_sum g hg a b) _

variable {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ρ : ℝ}

theorem paired_squared (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ)
    (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 * exp (-ρ) / 16) ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂P) + ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂Q) := by
  refine le_trans ?_ (twoPoint_squared g hg a b)
  rw [show (a - b)^2 * exp (-ρ) / 16 = (a - b)^2 / 8 * (exp (-ρ) / 2) by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (a - b)^2 / 8)]
  exact mul_le_mul_right (bretagnolleHuber hρ h) _

/-- Direct equal-prior risk in a metric space. The only geometric input is
the triangle inequality between the targets and the estimate. -/
theorem paired_squared_dist {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ)
    (g : Y → T) (hg : Measurable g) (a b : T) :
    ENNReal.ofReal (dist a b ^ 2 * exp (-ρ) / 4) ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ y, ENNReal.ofReal (dist (g y) a ^ 2) ∂P) +
        ∫⁻ y, ENNReal.ofReal (dist (g y) b ^ 2) ∂Q) := by
  have hu (x : T) : Measurable (fun y => dist (g y) x) :=
    (continuous_id.dist (continuous_const (y := x))).measurable.comp hg
  have H := separated_squared_sum hρ h _ _ (hu a) (hu b) (dist_nonneg (x := a) (y := b))
    (fun y => by rw [dist_comm (g y) a]; exact dist_triangle a (g y) b)
  refine le_trans ?_ (mul_le_mul_right H (1 / 2 : ℝ≥0∞))
  rw [show dist a b ^ 2 * exp (-ρ) / 4 =
      (1 / 2 : ℝ) * (dist a b ^ 2 * exp (-ρ) / 2) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [ENNReal.ofReal_div_of_pos zero_lt_two]

/-- For real estimates the direct bound improves the test reduction by a factor
of four. At zero cost the midpoint of the two targets attains the bound. -/
theorem paired_squared_direct (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ)
    (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 * exp (-ρ) / 4) ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ y, ENNReal.ofReal ((g y - a)^2) ∂P) + ∫⁻ y, ENNReal.ofReal ((g y - b)^2) ∂Q) := by
  simpa only [Real.dist_eq, sq_abs] using paired_squared_dist hρ h g hg a b

/-- Integrate the pairwise risk inequality over a coupling of the input laws.
Only the left side uses the cost certificate. For measurable costs the lower
integral is the expectation under the coupling. No moment bound is needed. -/
theorem coupled_squared_dist {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {K : Kernel X Y} {L : Kernel Z Y} [IsMarkovKernel K] [IsMarkovKernel L]
    {μ : Measure X} {ν : Measure Z} {γ : Measure (X × Z)}
    (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    (c : X × Z → ℝ)
    (hc : ∀ᵐ z ∂γ, 0 ≤ c z ∧ klDiv (K z.1) (L z.2) ≤ ENNReal.ofReal (c z))
    (g : Y → T) (hg : Measurable g) (a b : T) :
    ENNReal.ofReal (dist a b ^ 2 / 4) * (∫⁻ z, ENNReal.ofReal (Real.exp (-c z)) ∂γ) ≤
    (1 / 2 : ℝ≥0∞) * ((∫⁻ y, ENNReal.ofReal (dist (g y) a ^ 2) ∂μ.bind K) +
      ∫⁻ y, ENNReal.ofReal (dist (g y) b ^ 2) ∂ν.bind L) := by
  have hL (x : T) : Measurable (fun y => ENNReal.ofReal (dist (g y) x ^ 2)) :=
    (((continuous_id.dist (continuous_const (y := x))).measurable.comp hg).pow_const 2).ennreal_ofReal
  have hm : Measurable (fun z : X × Z => ∫⁻ y, ENNReal.ofReal (dist (g y) a ^ 2) ∂K z.1) :=
    ((hL a).lintegral_kernel (κ := K)).comp measurable_fst
  rw [← h₁, ← h₂, Measure.fst, Measure.snd,
    Measure.lintegral_bind K.aemeasurable (hL a).aemeasurable,
    Measure.lintegral_bind L.aemeasurable (hL b).aemeasurable,
    lintegral_map ((hL a).lintegral_kernel (κ := K)) measurable_fst,
    lintegral_map ((hL b).lintegral_kernel (κ := L)) measurable_snd,
    ← lintegral_add_left hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hc] with z hz
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
  exact paired_squared_dist hz.1 hz.2 g hg a b

end
end FormalDP.BinaryTesting
