import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.ZCDP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Pure differential privacy implies zCDP

A two-sided event inequality places the likelihood ratio between
exp(-ε) and exp(ε). Integrating the secant of a real power yields
the exact randomized-response moment. A hyperbolic-cosine ratio
bound gives ε²/2 for every real Rényi order greater than one.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  let f (z : ℝ) := z * Real.cosh z - Real.sinh z
  have hd (z : ℝ) : HasDerivAt f (z * Real.sinh z) z := by
    convert ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub
      (Real.hasDerivAt_sinh z) using 1 <;> first | rfl | simp
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by unfold f; fun_prop)
      (fun z _ => (hd z).hasDerivWithinAt)
      (fun z hz => mul_nonneg (interior_subset hz) (Real.sinh_nonneg_iff.mpr (interior_subset hz)))
  simpa only [f, zero_mul, Real.sinh_zero, sub_self, sub_nonneg] using hm (by simp) hx hx

/-- Subgaussian comparison with an arbitrary nonnegative starting point. -/
theorem cosh_ratio_le_exp {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh y / Real.cosh x ≤ Real.exp ((y^2 - x^2) / 2) := by
  let f (z : ℝ) := Real.cosh z * Real.exp (-(z^2 / 2))
  have hd (z : ℝ) : HasDerivAt f
      ((Real.sinh z - z * Real.cosh z) * Real.exp (-(z^2 / 2))) z := by
    have hg : HasDerivAt (fun t : ℝ => -(t^2 / 2)) (-z) z := by
      convert (((hasDerivAt_id' z).pow 2).div_const 2).neg using 1 <;> first | rfl | ring
    convert (Real.hasDerivAt_cosh z).mul hg.exp using 1 <;> first | rfl | ring
  have hm : AntitoneOn f (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by unfold f; fun_prop)
      (fun z _ => (hd z).hasDerivWithinAt) (fun z hz =>
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sinh_le_mul_cosh (interior_subset hz)))
          (Real.exp_pos _).le)
  rw [div_le_iff₀ (Real.cosh_pos _)]
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(y^2 / 2)))).mp
  rw [mul_comm (Real.exp _) (Real.cosh x), mul_assoc (Real.cosh x), ← Real.exp_add,
    show (y^2 - x^2)/2 + -(y^2 / 2) = -(x^2 / 2) by ring]
  exact hm hx (hx.trans hxy) hxy

/-- The expected secant at mean one for the two possible endpoint
likelihood ratios. -/
private theorem endpoint_moment {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (Real.exp ε - 1) / (Real.exp ε - Real.exp (-ε)) * Real.exp (-ε) ^ a +
      (1 - Real.exp (-ε)) / (Real.exp ε - Real.exp (-ε)) * Real.exp ε ^ a =
      Real.cosh ((a - 1 / 2) * ε) / Real.cosh (ε / 2) := by
  have hl := Real.exp_pos ε
  have hu : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hd : 0 < Real.exp ε - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h₁ : (Real.exp ε - 1) / (Real.exp ε - Real.exp (-ε)) =
      Real.exp ε / (Real.exp ε + 1) := by
    rw [div_eq_div_iff hd.ne' (by positivity), Real.exp_neg]
    field_simp
    ring
  have h₂ : (1 - Real.exp (-ε)) / (Real.exp ε - Real.exp (-ε)) =
      1 / (Real.exp ε + 1) := by
    rw [div_eq_div_iff hd.ne' (by positivity), Real.exp_neg]
    field_simp
    ring
  rw [h₁,h₂, ← Real.exp_mul, ← Real.exp_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, ← Real.exp_add]
  have hc : Real.cosh ((a - 1 / 2) * ε) * (2 * Real.exp (ε/2)) =
      Real.exp (ε + -ε * a) + Real.exp (ε * a) := by
    rw [Real.cosh_eq, ← mul_assoc, div_mul_cancel₀ _ (by norm_num), add_mul,
      ← Real.exp_add, ← Real.exp_add, add_comm]
    congr 2 <;> ring
  have hb : Real.cosh (ε / 2) * (2 * Real.exp (ε/2)) = Real.exp ε + 1 := by
    rw [Real.cosh_eq, ← mul_assoc, div_mul_cancel₀ _ (by norm_num), add_mul,
      ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_halves]
  rw [← hc, ← hb, mul_div_mul_right _ _ (by positivity)]

variable {Z : Type*} [MeasurableSpace Z] {ε : ℝ} {P Q : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Joint implication of the two event inequalities, with no density
assumed in the input. -/
theorem rnDeriv_bounds_of_pure (hp : P ≤ approxDPFactor ε • Q)
    (hq : Q ≤ approxDPFactor ε • P) :
    P ≪ Q ∧ ∀ᵐ z ∂Q, Real.exp (-ε) ≤ (P.rnDeriv Q z).toReal ∧
        (P.rnDeriv Q z).toReal ≤ Real.exp ε := by
  have ha : P ≪ Q := by
    intro s hs
    exact le_zero_iff.mp ((hp s).trans (by simp [hs]))
  have hu : P.rnDeriv Q ≤ᵐ[Q] fun _ => approxDPFactor ε := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_rnDeriv Q)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv ha, setLIntegral_const]
    exact hp s
  have hl : (fun _ => (1 : ℝ≥0∞)) ≤ᵐ[Q] fun z => approxDPFactor ε * P.rnDeriv Q z := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [setLIntegral_const, one_mul, lintegral_const_mul _ (P.measurable_rnDeriv Q),
      Measure.setLIntegral_rnDeriv ha]
    exact hq s
  refine ⟨ha,?_⟩
  filter_upwards [hu,hl, Measure.rnDeriv_ne_top P Q] with z h₁ h₂ h₃
  have h₄ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₃) h₂
  have h₅ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h₄
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h₅
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀' (Real.exp_pos _)]
  exact ⟨h₄, h₅⟩

private theorem integral_secant (f : Z → ℝ) (hf : Measurable f) (hi : Integrable f Q)
    (hm : ∫ z, f z ∂Q = 1) {l u : ℝ} (hl : 0 ≤ l) (hu : l < u)
    (h : ∀ᵐ z ∂Q, l ≤ f z ∧ f z ≤ u) {a : ℝ} (ha : 1 ≤ a) :
    Integrable (fun z => f z ^ a) Q ∧
      (∫ z, f z ^ a ∂Q) ≤ (u - 1) / (u - l) * l ^ a + (1 - l) / (u - l) * u ^ a := by
  let g (x : ℝ) := (u - x) / (u - l) * l ^ a + (x - l) / (u - l) * u ^ a
  have hd := sub_pos.mpr hu
  have hb : ∀ᵐ z ∂Q, f z ^ a ≤ g (f z) := by
    filter_upwards [h] with z hz
    have hl' := div_nonneg (sub_nonneg.mpr hz.2) hd.le
    have hu' := div_nonneg (sub_nonneg.mpr hz.1) hd.le
    have hw : (u - f z) / (u - l) + (f z - l) / (u - l) = 1 := by field_simp; ring
    have he : (u - f z) / (u - l) * l + (f z - l) / (u - l) * u = f z := by field_simp; ring
    have hc := (convexOn_rpow ha).2 (show l ∈ Ici (0 : ℝ) from hl)
      (show u ∈ Ici (0 : ℝ) from hl.trans hu.le) hl' hu' hw
    simp only [smul_eq_mul, he] at hc
    exact hc
  have h₁ := (((integrable_const u).sub hi).div_const (u - l)).mul_const (l ^ a)
  have h₂ := ((hi.sub (integrable_const l)).div_const (u - l)).mul_const (u ^ a)
  have hg : Integrable (fun z => g (f z)) Q := h₁.add h₂
  have hfi : Integrable (fun z => f z ^ a) Q := by
    refine hg.mono' (hf.pow_const _).aestronglyMeasurable ?_
    filter_upwards [h,hb] with z hz h'
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hl.trans hz.1) _)]
    exact h'
  refine ⟨hfi, (integral_mono_ae hfi hg hb).trans_eq ?_⟩
  unfold g
  simp only [Pi.sub_apply] at h₁ h₂
  rw [integral_add h₁ h₂, integral_mul_const, integral_mul_const, integral_div, integral_div,
    integral_sub (integrable_const _) hi, integral_sub hi (integrable_const _), hm]
  simp

/-- The randomized-response moment bound for all real orders. The
zero-budget case is equality of laws and does not divide by zero. -/
theorem renyiMoment_le_cosh_of_pure (a : RenyiOrder) (hε : 0 ≤ ε)
    (hp : P ≤ approxDPFactor ε • Q) (hq : Q ≤ approxDPFactor ε • P) :
    renyiMoment a P Q ≤ ENNReal.ofReal
      (Real.cosh (((a : ℝ) - 1 / 2) * ε) / Real.cosh (ε / 2)) := by
  rcases hε.eq_or_lt with he | hε
  · subst ε
    simp [approxDPFactor] at hp hq
    rw [le_antisymm hp hq, renyiMoment_self]
    simp
  obtain ⟨hac,hb⟩ := rnDeriv_bounds_of_pure hp hq
  let f (z) := (P.rnDeriv Q z).toReal
  have hm : ∫ z, f z ∂Q = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  obtain ⟨hi,he⟩ := integral_secant f (P.measurable_rnDeriv Q).ennreal_toReal
    Measure.integrable_toReal_rnDeriv hm (Real.exp_pos _).le
    (Real.exp_lt_exp.mpr (neg_lt_self hε)) hb a.property.le
  rw [renyiMoment_of_ac _ _ _ hac, ← endpoint_moment hε]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal he)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top P Q] with z hz
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (zero_le_one.trans a.property.le), ENNReal.ofReal_toReal hz]

/-- Pure ε-DP implies the quadratic zCDP budget at all orders. -/
theorem renyiDivergence_le_of_pure (a : RenyiOrder) (hε : 0 ≤ ε)
    (hp : P ≤ approxDPFactor ε • Q) (hq : Q ≤ approxDPFactor ε • P) :
    renyiDivergence a P Q ≤ ((a : ℝ) * (ε^2 / 2) : ℝ) := by
  rw [renyiDivergence_le_iff_moment]
  refine (renyiMoment_le_cosh_of_pure a hε hp hq).trans (ENNReal.ofReal_le_ofReal ?_)
  have ha := a.property
  have hy : ε / 2 ≤ ((a : ℝ) - 1 / 2) * ε := by nlinarith
  refine (cosh_ratio_le_exp (by positivity) hy).trans_eq ?_
  congr 1
  ring

/-- Relation-based form for a public channel, allowing any input
type and a different adjacency relation for each client. -/
theorem IsApproxDPKernel.renyi_le_of_zero_defect {D : Type*} [MeasurableSpace D]
    {K : Kernel D Z} [IsMarkovKernel K] {R : D → D → Prop}
    (h : IsApproxDPKernel K R ε 0) (hε : 0 ≤ ε) {x y : D}
    (hxy : R x y) (hyx : R y x) (a : RenyiOrder) :
    renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * (ε^2 / 2) : ℝ) := by
  have he {S T} (hST : R S T) : K S ≤ approxDPFactor ε • K T := by
    apply Measure.le_iff.mpr
    intro B hB
    simpa [Measure.smul_apply, approxDPDefect] using h S T hST B hB
  exact renyiDivergence_le_of_pure a hε (he hxy) (he hyx)

/-- Conversion at the existing record-replacement interface. -/
theorem IsApproxDP.toZCDP_of_zero_defect {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : Mechanism X Z n) (h : IsApproxDP M ε 0) (hε : 0 ≤ ε) :
    IsZCDP M (ε^2 / 2) := by
  exact fun _ _ hST => IsApproxDPKernel.renyi_le_of_zero_defect h hε hST hST.symm

end FormalDP
end
