import FormalDP.Probability.Testing
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Testing advantage and trade-off comparison

The null law is P and the alternative is Q. The testing advantage at slope t
is the supremum of E_Q φ - t E_P φ over all randomized tests. This is the
hockey-stick orientation needed to compare likelihood-ratio moments under P.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Optimal nonnegative testing advantage at a nonnegative slope. -/
def testingAdvantage (P Q : Measure Y) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ φ : RandomizedTest Y, φ.rejection Q - t * φ.rejection P

theorem testingAdvantage_le_one (P Q : Measure Y) [IsProbabilityMeasure Q] (t : ℝ≥0∞) :
    testingAdvantage P Q t ≤ 1 := by
  apply iSup_le
  intro φ
  exact (tsub_le_self).trans (φ.rejection_le_one Q)

/-- An event-wise hockey-stick bound controls every `[0,1]`-valued
measurable randomized test.  No absolute continuity is required. -/
theorem randomizedTest_rejection_le_of_event_le (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c b : ℝ≥0∞)
    (h : ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b)
    (φ : RandomizedTest Y) :
    φ.rejection Q ≤ c * φ.rejection P + b := by
  let f : Y → ℝ := fun y => (φ.toFun y).toReal
  have hf_meas : Measurable f := φ.measurable.ennreal_toReal
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => ENNReal.toReal_nonneg
  have hf_le_one : ∀ y, f y ≤ 1 := by
    intro y
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (φ.le_one y)
  have hcoe (y : Y) : ENNReal.ofReal (f y) = φ.toFun y := by
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (φ.le_one y))
  have htail_meas (R : Measure Y) : Measurable (fun t : ℝ => R {y | t < f y}) := by
    have ha : Antitone (fun t : ℝ => R {y | t < f y}) := by
      intro s t hst
      exact measure_mono (fun _ hy => hst.trans_lt hy)
    exact ha.measurable
  have hrestrict (R : Measure Y) :
      (∫⁻ t in Ioi (0 : ℝ), R {y | t < f y}) =
        ∫⁻ t in Ioc (0 : ℝ) 1, R {y | t < f y} := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hz : (∫⁻ t in Ioi (1 : ℝ), R {y | t < f y}) = 0 := by
      have hz_ae : (fun t : ℝ => R {y | t < f y}) =ᵐ[volume.restrict (Ioi 1)]
          (fun _ => 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hempty : {y | t < f y} = ∅ := by
          ext y
          simp only [mem_ofPred_eq, mem_empty_iff_false]
          exact iff_false_intro (not_lt.mpr ((hf_le_one y).trans ht.le))
        simp only [hempty, measure_empty]
      exact (lintegral_congr_ae hz_ae).trans lintegral_zero
    rw [hz, add_zero]
  have hcake (R : Measure Y) :
      (∫⁻ y, φ.toFun y ∂R) = ∫⁻ t in Ioc (0 : ℝ) 1, R {y | t < f y} := by
    rw [← hrestrict R, ← lintegral_eq_lintegral_meas_lt R
      (Filter.Eventually.of_forall hf_nonneg) hf_meas.aemeasurable]
    exact lintegral_congr fun y => (hcoe y).symm
  rw [RandomizedTest.rejection, RandomizedTest.rejection, hcake Q, hcake P]
  calc
    (∫⁻ t in Ioc (0 : ℝ) 1, Q {y | t < f y}) ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, (c * P {y | t < f y} + b) := by
      apply lintegral_mono
      intro t
      exact h {y | t < f y} (measurableSet_lt measurable_const hf_meas)
    _ = c * (∫⁻ t in Ioc (0 : ℝ) 1, P {y | t < f y}) + b := by
      rw [lintegral_add_left ((htail_meas P).const_mul c),
        lintegral_const_mul c (htail_meas P)]
      simp

/-- The supremum over randomized tests is exactly the event-wise
hockey-stick bound, without any domination assumption. -/
theorem testingAdvantage_le_iff_event (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c b : ℝ≥0∞) :
    testingAdvantage P Q c ≤ b ↔
      ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b := by
  constructor
  · intro h A hA
    let φ := RandomizedTest.indicator A hA
    have hφ : φ.rejection Q - c * φ.rejection P ≤ b :=
      (le_iSup (fun ψ : RandomizedTest Y => ψ.rejection Q - c * ψ.rejection P) φ).trans h
    simpa only [φ, RandomizedTest.rejection_indicator, add_comm] using tsub_le_iff_right.mp hφ
  · intro h
    apply iSup_le
    intro φ
    exact tsub_le_iff_right.mpr (by
      simpa only [add_comm] using randomizedTest_rejection_le_of_event_le P Q c b h φ)

/-- Exact duality with all affine lower bounds on the testing trade-off.
No optimal test or finite divergence is assumed. -/
theorem testingAdvantage_le_iff_tradeoff (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t δ : ℝ≥0∞) :
    testingAdvantage P Q t ≤ δ ↔ ∀ a : ℝ≥0∞, a ≤ 1 →
      1 - (δ + t * a) ≤ testTradeoff P Q a := by
  constructor
  · intro h a _
    apply (le_testTradeoff_iff P Q a _).mpr
    intro φ hφ
    have hb : φ.rejection Q - t * φ.rejection P ≤ δ :=
      (le_iSup (fun φ : RandomizedTest Y => φ.rejection Q - t * φ.rejection P) φ).trans h
    have he : φ.rejection Q ≤ δ + t * a :=
      (tsub_le_iff_right.mp hb).trans (add_le_add le_rfl (mul_le_mul_right hφ t))
    exact tsub_le_tsub_left he 1
  · intro h
    apply iSup_le
    intro φ
    have hh := (h (φ.rejection P) (φ.rejection_le_one P)).trans
      (testTradeoff_le P Q (φ.rejection P) φ le_rfl)
    have he : φ.rejection Q ≤ δ + t * φ.rejection P :=
      (ENNReal.sub_le_sub_iff_left (φ.rejection_le_one Q) ENNReal.one_ne_top).mp hh
    exact tsub_le_iff_right.mpr he

/-- A pointwise larger trade-off has no larger testing advantage, even when
the two experiments live on different measurable spaces. -/
theorem testingAdvantage_le_of_tradeoff_le (P Q : Measure Y) (P₀ Q₀ : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (h : ∀ a : ℝ≥0∞, a ≤ 1 → testTradeoff P₀ Q₀ a ≤ testTradeoff P Q a)
    (t : ℝ≥0∞) : testingAdvantage P Q t ≤ testingAdvantage P₀ Q₀ t := by
  apply (testingAdvantage_le_iff_tradeoff P Q t _).mpr
  intro a ha
  exact ((testingAdvantage_le_iff_tradeoff P₀ Q₀ t _).mp le_rfl a ha).trans (h a ha)

/-- Every test is bounded by the positive part of the likelihood ratio. -/
theorem testingAdvantage_le_lintegral_rnDeriv_sub (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (t : ℝ≥0∞) :
    testingAdvantage P Q t ≤ ∫⁻ y, Q.rnDeriv P y - t ∂P := by
  apply iSup_le
  intro φ
  apply tsub_le_iff_right.mpr
  rw [RandomizedTest.rejection, ← lintegral_rnDeriv_mul hQP φ.measurable.aemeasurable]
  calc
    _ ≤ ∫⁻ y, (Q.rnDeriv P y - t) + t * φ.toFun y ∂P := by
      apply lintegral_mono
      intro y
      calc
        Q.rnDeriv P y * φ.toFun y ≤ ((Q.rnDeriv P y - t) + t) * φ.toFun y :=
          mul_le_mul_left (le_tsub_add) _
        _ = (Q.rnDeriv P y - t) * φ.toFun y + t * φ.toFun y := by rw [add_mul]
        _ ≤ (Q.rnDeriv P y - t) + t * φ.toFun y := by
          simpa using add_le_add (mul_le_mul_right (φ.le_one y) (Q.rnDeriv P y - t)) le_rfl
    _ = _ := by rw [lintegral_add_left (by fun_prop), lintegral_const_mul t φ.measurable]; rfl

/-- The likelihood-ratio threshold attains the testing advantage. The formula
retains an extended integral and only requires a finite slope. -/
theorem testingAdvantage_eq_lintegral_rnDeriv_sub (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    testingAdvantage P Q t = ∫⁻ y, Q.rnDeriv P y - t ∂P := by
  apply le_antisymm (testingAdvantage_le_lintegral_rnDeriv_sub P Q hQP t)
  let A := {y | t < Q.rnDeriv P y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hs : Function.support (fun y => Q.rnDeriv P y - t) ⊆ A := by
    intro y hy
    by_contra h
    exact hy (tsub_eq_zero_of_le (not_lt.mp h))
  rw [← setLIntegral_eq_of_support_subset hs]
  have hfinite : (∫⁻ _ in A, t ∂P) ≠ ⊤ := by
    simp only [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ht (measure_ne_top _ _)
  rw [lintegral_sub measurable_const hfinite (by
    filter_upwards [ae_restrict_mem hA] with y hy using le_of_lt hy)]
  rw [Measure.setLIntegral_rnDeriv hQP, lintegral_const, Measure.restrict_apply_univ]
  have hh := le_iSup (fun φ : RandomizedTest Y => φ.rejection Q - t * φ.rejection P)
    (RandomizedTest.indicator A hA)
  simpa only [RandomizedTest.rejection_indicator, testingAdvantage] using hh

/-- The zero-significance endpoint characterizes domination of the alternative. -/
theorem testTradeoff_zero_eq_one_iff (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    testTradeoff P Q 0 = 1 ↔ Q ≪ P := by
  constructor
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hP
    have ht := testTradeoff_le P Q 0 (RandomizedTest.indicator A hA)
      (by simp only [RandomizedTest.rejection_indicator, hP]; exact le_rfl)
    rw [h, RandomizedTest.typeII, RandomizedTest.rejection_indicator] at ht
    have hQ : Q A ≤ 0 := (ENNReal.sub_le_sub_iff_left (prob_le_one) ENNReal.one_ne_top).mp
      (by simpa using ht)
    exact le_antisymm hQ bot_le
  · exact testTradeoff_zero_of_absolutelyContinuous P Q

/-- Testing order controls every positive-part likelihood-ratio integral. -/
theorem lintegral_rnDeriv_sub_le_of_tradeoff_le (P Q : Measure Y) (P₀ Q₀ : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (hQP : Q ≪ P) (hQ₀P₀ : Q₀ ≪ P₀)
    (h : ∀ a : ℝ≥0∞, a ≤ 1 → testTradeoff P₀ Q₀ a ≤ testTradeoff P Q a)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ y, Q.rnDeriv P y - t ∂P) ≤ ∫⁻ z, Q₀.rnDeriv P₀ z - t ∂P₀ := by
  rw [← testingAdvantage_eq_lintegral_rnDeriv_sub P Q hQP t ht,
    ← testingAdvantage_eq_lintegral_rnDeriv_sub P₀ Q₀ hQ₀P₀ t ht]
  exact testingAdvantage_le_of_tradeoff_le P Q P₀ Q₀ h t

/-- A reference test attaining a supporting affine bound transfers its entire
significance-level trade-off from a testing-advantage comparison. -/
theorem testTradeoff_le_of_testingAdvantage_le_of_test
    (P Q : Measure Y) (P₀ Q₀ : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (ψ : RandomizedTest Z) (t : ℝ≥0∞)
    (hsupport : testingAdvantage P₀ Q₀ t + t * ψ.rejection P₀ = ψ.rejection Q₀)
    (h : testingAdvantage P Q t ≤ testingAdvantage P₀ Q₀ t) :
    testTradeoff P₀ Q₀ (ψ.rejection P₀) ≤ testTradeoff P Q (ψ.rejection P₀) := by
  apply (le_testTradeoff_iff _ _ _ _).mpr
  intro φ hφ
  have hb : φ.rejection Q - t * φ.rejection P ≤ testingAdvantage P₀ Q₀ t :=
    (le_iSup (fun φ : RandomizedTest Y => φ.rejection Q - t * φ.rejection P) φ).trans h
  have he : φ.rejection Q ≤ ψ.rejection Q₀ := by
    calc
      _ ≤ testingAdvantage P₀ Q₀ t + t * φ.rejection P := tsub_le_iff_right.mp hb
      _ ≤ testingAdvantage P₀ Q₀ t + t * ψ.rejection P₀ :=
        add_le_add le_rfl (mul_le_mul_right hφ t)
      _ = _ := hsupport
  exact (testTradeoff_le P₀ Q₀ _ ψ le_rfl).trans (tsub_le_tsub_left he 1)

/-- Likelihood threshold events attain an exact supporting affine bound. -/
theorem testingAdvantage_add_threshold (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    testingAdvantage P Q t + t * P {y | t < Q.rnDeriv P y} =
      Q {y | t < Q.rnDeriv P y} := by
  let A := {y | t < Q.rnDeriv P y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (Q.measurable_rnDeriv P)
  have hle : (∫⁻ _ in A, t ∂P) ≤ ∫⁻ y in A, Q.rnDeriv P y ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with y hy using hy.le
  rw [lintegral_const, Measure.setLIntegral_rnDeriv hQP, Measure.restrict_apply_univ] at hle
  have hfin : (∫⁻ _ in A, t ∂P) ≠ ⊤ := by
    simp only [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ht (measure_ne_top _ _)
  have hs : Function.support (fun y => Q.rnDeriv P y - t) ⊆ A := by
    intro y hy
    exact lt_of_not_ge (fun hn => hy (tsub_eq_zero_of_le hn))
  rw [testingAdvantage_eq_lintegral_rnDeriv_sub P Q hQP t ht,
    ← setLIntegral_eq_of_support_subset hs,
    lintegral_sub measurable_const hfin (by
      filter_upwards [ae_restrict_mem hA] with y hy using hy.le),
    Measure.setLIntegral_rnDeriv hQP, lintegral_const, Measure.restrict_apply_univ]
  exact tsub_add_cancel_of_le hle

end FormalDP
end
