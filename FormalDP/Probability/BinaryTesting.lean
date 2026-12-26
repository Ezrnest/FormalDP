import FormalDP.Probability.TotalVariation
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Binary testing and relative entropy

The acceptance set selects the first law. Error is the sum of the two
error probabilities. Probability TV is half the variation norm.
-/

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace FormalDP.BinaryTesting
noncomputable section

variable {Y : Type*} [MeasurableSpace Y]

/-- Infimum of the sum of type I and type II errors over measurable tests. -/
def testingError (P Q : Measure Y) : ℝ≥0∞ :=
  ⨅ s : Set Y, ⨅ _ : MeasurableSet s, P sᶜ + Q s

theorem testingError_le (P Q : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    testingError P Q ≤ P sᶜ + Q s :=
  iInf₂_le s hs

/-- One-sided event differences suffice since a test can be complemented. -/
theorem probabilityTV_eq_sup (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV P Q = ⨆ s : Set Y, ⨆ _ : MeasurableSet s, P s - Q s := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
  · have he (t : Set Y) :
        ENNReal.ofReal (P.real t - Q.real t) = P t - Q t := by
      rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    rcases le_total (Q.real s) (P.real s) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), he]
      exact le_iSup₂ (f := fun t (_ : MeasurableSet t) => P t - Q t) s hs
    · rw [abs_of_nonpos (sub_nonpos.mpr h),
        show -(P.real s - Q.real s) = P.real sᶜ - Q.real sᶜ by
          rw [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs]
          ring, he]
      exact le_iSup₂ (f := fun t (_ : MeasurableSet t) => P t - Q t) sᶜ hs.compl
  · exact tsub_le_iff_right.mpr ((probabilityTV_event_oneSided_le P Q s hs).trans_eq (add_comm _ _))

theorem testingError_eq_one_sub_tv (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    testingError P Q = 1 - probabilityTV P Q := by
  rw [probabilityTV_eq_sup]
  have h (s : Set Y) (hs : MeasurableSet s) : 1 - (P sᶜ + Q s) = P s - Q s := by
    rw [tsub_add_eq_tsub_tsub, prob_compl_eq_one_sub hs, ENNReal.sub_sub_cancel
      ENNReal.one_ne_top prob_le_one]
  have he : testingError P Q ≤ 1 := by simpa using testingError_le P Q MeasurableSet.empty
  apply le_antisymm
  · have ht : (⨆ s : Set Y, ⨆ _ : MeasurableSet s, P s - Q s) ≤ 1 - testingError P Q := by
      refine iSup₂_le fun s hs => ?_
      rw [← h s hs]
      exact tsub_le_tsub_left (testingError_le P Q hs) _
    exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top he).symm.le.trans (tsub_le_tsub_left ht _)
  · refine le_iInf₂ fun s hs => ?_
    rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right, h s hs]
    exact le_iSup₂ (f := fun t (_ : MeasurableSet t) => P t - Q t) s hs

variable {P Q : Measure Y}

/-- A Hahn decomposition supplies an optimal test, even without densities. -/
theorem testingError_of_hahn {s : Set Y} (h : IsHahnDecomposition Q P s) :
    testingError P Q = P sᶜ + Q s := by
  let μ := Q.restrict s + P.restrict sᶜ
  have hP : μ ≤ P :=
    (add_le_add_left h.le_on _).trans_eq (Measure.restrict_add_restrict_compl h.measurableSet)
  have hQ : μ ≤ Q :=
    (add_le_add_right h.ge_on_compl _).trans_eq (Measure.restrict_add_restrict_compl h.measurableSet)
  refine le_antisymm (testingError_le P Q h.measurableSet) (le_iInf₂ fun t ht => ?_)
  calc
    P sᶜ + Q s = μ Set.univ := by simp [μ, add_comm]
    _ = μ tᶜ + μ t := by rw [add_comm, measure_add_measure_compl ht]
    _ ≤ P tᶜ + Q t := add_le_add (hP _) (hQ _)

/-- Mathlib uses the full variation norm for measures. In the probability
convention the distance is half that norm. -/
theorem testingError_eq_one_sub_half_tvDist (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    testingError P Q = ENNReal.ofReal (1 - tvDist P Q / 2) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition Q P
  rw [testingError_of_hahn hs, tvDist_comm P Q, hs.tvDist_eq]
  have h : 1 - (P.real s - Q.real s + (Q.real sᶜ - P.real sᶜ)) / 2 = P.real sᶜ + Q.real s := by
    rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet]
    ring
  rw [h, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  simp

private theorem testing_tangent (ρ l : ℝ) :
    exp (-ρ) * ((ρ - l) / 2 + 1) ≤ exp (-ρ / 2) * exp (-l / 2) := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos (-ρ)).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem testing_square {d u v t z : ℝ} (hd : 0 ≤ d) (huv : d ≤ u + v)
    (ht : 0 ≤ t) (hz : 0 ≤ z) :
    d^2 * (t * z) - d^2 * t^2 * ((1 + z^2) / 4) ≤ u^2 + z^2 * v^2 := by
  have h := mul_le_mul_of_nonneg_right huv (by positivity : 0 ≤ d * t * z)
  linarith only [h, sq_nonneg (u - d * t * z / 2), sq_nonneg (z * v - d * t / 2)]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ρ : ℝ}

/-- The losses may be unbounded. Integrate a signed lower bound under the
first law, keeping only the absolutely continuous part of the second law.
Indicators give the usual testing inequality, while distances give a direct
quadratic risk bound without first constructing a test. -/
theorem separated_squared_sum (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ)
    (u v : Y → ℝ) (hu : Measurable u) (hv : Measurable v) {d : ℝ}
    (hd : 0 ≤ d) (huv : ∀ y, d ≤ u y + v y) :
    ENNReal.ofReal (d^2 * exp (-ρ) / 2) ≤
      (∫⁻ y, ENNReal.ofReal (u y ^ 2) ∂P) + ∫⁻ y, ENNReal.ofReal (v y ^ 2) ∂Q := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hmean := ENNReal.toReal_le_of_le_ofReal hρ h
  rw [toReal_klDiv_of_measure_eq hac (by simp)] at hmean
  let r := fun y => (Q.rnDeriv P y).toReal
  have hr : Integrable r P := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ y, r y ∂P ≤ 1 := by
    simpa only [Measure.restrict_univ, probReal_univ] using
      (Measure.setIntegral_toReal_rnDeriv_le (μ := Q) (ν := P) (measure_ne_top Q Set.univ))
  let w := fun y => d^2 * exp (-ρ) * (((ρ - llr P Q y) / 2 + 1) - (1 + r y) / 4)
  have ha : Integrable (fun y => (ρ - llr P Q y) / 2) P :=
    ((integrable_const ρ).sub hi).div_const 2
  have hb : Integrable (fun y => 1 + r y) P := (integrable_const _).add hr
  have hc : Integrable (fun y => (ρ - llr P Q y) / 2 + 1) P := ha.add (integrable_const _)
  have hw : Integrable w P := (hc.sub (hb.div_const 4)).const_mul _
  have hw₁ : d^2 * exp (-ρ) / 2 ≤ ∫ y, w y ∂P := by
    unfold w
    rw [integral_const_mul, integral_sub hc (hb.div_const 4),
      integral_add ha (integrable_const _), integral_div, integral_sub (integrable_const _) hi,
      integral_div, integral_add (integrable_const _) hr]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hw₂ : ∀ᵐ y ∂P, w y ≤ u y ^ 2 + r y * v y ^ 2 := by
    filter_upwards [exp_neg_llr hac] with y hy
    have hsq := testing_square hd (huv y) (exp_pos (-ρ / 2)).le (exp_pos (-llr P Q y / 2)).le
    have hexp (t : ℝ) : exp (-t / 2) ^ 2 = exp (-t) := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [hexp, hexp, hy] at hsq
    have ht := mul_le_mul_of_nonneg_left (testing_tangent ρ (llr P Q y)) (sq_nonneg d)
    unfold w r
    linarith only [hsq, ht]
  have hv' : Measurable (fun y => ENNReal.ofReal (v y ^ 2)) := (hv.pow_const 2).ennreal_ofReal
  refine (ENNReal.ofReal_le_ofReal hw₁).trans ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  refine le_trans ?_ (add_le_add le_rfl (lintegral_mono' (Q.withDensity_rnDeriv_le P) le_rfl))
  rw [lintegral_withDensity_eq_lintegral_mul _ (Q.measurable_rnDeriv P) hv',
    ← lintegral_add_left (hu.pow_const 2).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [hw₂] with y hy
  refine (ENNReal.ofReal_le_ofReal hy).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact add_le_add le_rfl (mul_le_mul_left ENNReal.ofReal_toReal_le _)

private theorem indicator_error (P : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    (∫⁻ y, ENNReal.ofReal ((s.indicator (fun _ => (1 : ℝ)) y)^2) ∂P) = P s := by
  have h (y : Y) : ENNReal.ofReal ((s.indicator (fun _ => (1 : ℝ)) y)^2) =
      s.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    by_cases hy : y ∈ s <;> simp [hy]
  simp_rw [h]
  rw [lintegral_indicator_const hs, one_mul]

/-- The acceptance region s decides for P. No optimizing test is needed. -/
theorem bretagnolleHuber_event (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ)
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (exp (-ρ) / 2) ≤ P sᶜ + Q s := by
  have H := separated_squared_sum hρ h (sᶜ.indicator (fun _ => (1 : ℝ)))
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs.compl)
    (measurable_const.indicator hs) zero_le_one
    (fun y => by by_cases hy : y ∈ s <;> simp [hy])
  simpa only [indicator_error P hs.compl, indicator_error Q hs, one_pow, one_mul] using H

/-- Bretagnolle–Huber for a one-sided KL bound. -/
theorem bretagnolleHuber (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ) :
    ENNReal.ofReal (exp (-ρ) / 2) ≤ testingError P Q :=
  le_iInf₂ fun _ hs => bretagnolleHuber_event hρ h hs

end
end FormalDP.BinaryTesting
