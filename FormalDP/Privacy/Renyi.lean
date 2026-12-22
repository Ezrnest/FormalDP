import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Privacy / Renyi

Rényi divergence for orders above one satisfies data processing and product identities.
-/

section

/-! Conditional power-moment contraction for the Rényi data-processing proof. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- Jensen followed by total expectation, expressed without requiring finite output moments. -/
theorem lintegral_condExp_rpow_le (hm : m ≤ mΩ) [SigmaFinite (Q.trim hm)]
    {a : ℝ} (ha : 1 ≤ a) {f : Ω → ℝ} (hf : Integrable f Q)
    (hnonneg : 0 ≤ᵐ[Q] f) (hpow : Integrable (fun x => f x ^ a) Q) :
    (∫⁻ x, ENNReal.ofReal ((Q[f | m] x) ^ a) ∂Q) ≤
      ∫⁻ x, ENNReal.ofReal (f x ^ a) ∂Q := by
  have hj := (convexOn_rpow ha).map_condExp_le hm
    (Real.continuous_rpow_const (zero_le_one.trans ha)).continuousOn.lowerSemicontinuousOn
    hnonneg isClosed_Ici hf hpow
  have hpnonneg : 0 ≤ᵐ[Q] (fun x => f x ^ a) := by
    filter_upwards [hnonneg] with x hx using Real.rpow_nonneg hx _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Q[(fun x => f x ^ a) | m] x) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [hj] with x hx using ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal (∫ x, Q[(fun x => f x ^ a) | m] x ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal integrable_condExp (condExp_nonneg hpnonneg)).symm
    _ = ENNReal.ofReal (∫ x, f x ^ a ∂Q) := by rw [integral_condExp hm]
    _ = _ := ofReal_integral_eq_lintegral_ofReal hpow hpnonneg
end FormalDP
end

end

section

/-! The order-greater-than-one Rényi divergence in `def:zcdp`.
Absolute-continuity failure and infinite power integrals are retained as infinity.
Only orders greater than one are represented; no convention for other orders is asserted. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

abbrev RenyiOrder := {a : ℝ // 1 < a}

/-- Extended likelihood-ratio power integral, with the required singular-part convention. -/
def renyiMoment {Z : Type*} [MeasurableSpace Z] (a : RenyiOrder)
    (P Q : Measure Z) : ℝ≥0∞ := by
  classical
  exact if P ≪ Q then ∫⁻ z, (P.rnDeriv Q z) ^ (a : ℝ) ∂Q else ⊤

/-- Extended logarithm is essential: an infinite moment must not turn into a finite real. -/
def renyiDivergence {Z : Type*} [MeasurableSpace Z] (a : RenyiOrder)
    (P Q : Measure Z) : EReal :=
  (((a : ℝ) - 1)⁻¹ : ℝ) * ENNReal.log (renyiMoment a P Q)

variable {Z : Type*} [MeasurableSpace Z]

theorem renyiMoment_of_ac (a : RenyiOrder) (P Q : Measure Z) (h : P ≪ Q) :
    renyiMoment a P Q = ∫⁻ z, (P.rnDeriv Q z) ^ (a : ℝ) ∂Q := by
  simp [renyiMoment, h]

theorem renyiMoment_eq_top_iff (a : RenyiOrder) (P Q : Measure Z) :
    renyiMoment a P Q = ⊤ ↔ ¬ P ≪ Q ∨
      (∫⁻ z, (P.rnDeriv Q z) ^ (a : ℝ) ∂Q) = ⊤ := by
  by_cases h : P ≪ Q <;> simp [renyiMoment, h]

theorem renyiDivergence_eq_top_iff (a : RenyiOrder) (P Q : Measure Z) :
    renyiDivergence a P Q = ⊤ ↔ renyiMoment a P Q = ⊤ := by
  have hpos : 0 < ((a : ℝ) - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr a.property)
  rw [renyiDivergence, EReal.mul_eq_top]
  simp [hpos, hpos.not_gt]

theorem renyiDivergence_of_not_ac (a : RenyiOrder) (P Q : Measure Z) (h : ¬ P ≪ Q) :
    renyiDivergence a P Q = ⊤ :=
  (renyiDivergence_eq_top_iff a P Q).mpr ((renyiMoment_eq_top_iff a P Q).mpr (Or.inl h))

theorem renyiMoment_self (a : RenyiOrder) (P : Measure Z) [IsProbabilityMeasure P] :
    renyiMoment a P P = 1 := by
  rw [renyiMoment_of_ac a P P (Measure.AbsolutelyContinuous.refl P)]
  calc
    _ = ∫⁻ _ : Z, (1 : ℝ≥0∞) ∂P := lintegral_congr_ae (by
      filter_upwards [P.rnDeriv_self] with z hz
      simp [hz])
    _ = 1 := by simp

theorem renyiDivergence_self (a : RenyiOrder) (P : Measure Z) [IsProbabilityMeasure P] :
    renyiDivergence a P P = 0 := by
  simp [renyiDivergence, renyiMoment_self]

/-- On a finite positive moment the definition agrees with the usual real logarithm formula. -/
theorem renyiDivergence_finite_formula (a : RenyiOrder) (P Q : Measure Z)
    (hzero : renyiMoment a P Q ≠ 0) (htop : renyiMoment a P Q ≠ ⊤) :
    renyiDivergence a P Q =
      (((a : ℝ) - 1)⁻¹ * Real.log (renyiMoment a P Q).toReal : ℝ) := by
  simp [renyiDivergence, ENNReal.log, hzero, htop, EReal.coe_mul]
/-- Probability normalization prevents a negative or minus-infinite Rényi divergence. -/
theorem one_le_renyiMoment (a : RenyiOrder) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : 1 ≤ renyiMoment a P Q := by
  by_cases hac : P ≪ Q
  · rw [renyiMoment_of_ac a P Q hac]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q
      (Real.HolderConjugate.conjExponent a.property)
      (P.measurable_rnDeriv Q).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ,
      P.lintegral_rnDeriv hac] at h
    have ha : 0 < (1 / (a : ℝ)) := one_div_pos.mpr (lt_trans zero_lt_one a.property)
    rw [← ENNReal.one_rpow (1 / (a : ℝ))] at h
    exact (ENNReal.rpow_le_rpow_iff ha).mp h
  · simp [renyiMoment, hac]

theorem renyiDivergence_nonneg (a : RenyiOrder) (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : 0 ≤ renyiDivergence a P Q := by
  apply EReal.mul_nonneg
  · exact EReal.coe_nonneg.mpr (le_of_lt (inv_pos.mpr (sub_pos.mpr a.property)))
  · exact ENNReal.zero_le_log_iff.mpr (one_le_renyiMoment a P Q)
end FormalDP
end

end

section

/-! Rényi data processing under arbitrary measurable deterministic output maps. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Converting the RN power to real coordinates preserves its nonnegative integral. -/
theorem lintegral_rnDeriv_rpow_eq (a : RenyiOrder) (P Q : Measure X)
    [IsFiniteMeasure P] :
    (∫⁻ x, (P.rnDeriv Q x) ^ (a : ℝ) ∂Q) =
      ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal ^ (a : ℝ)) ∂Q := by
  apply lintegral_congr_ae
  filter_upwards [P.rnDeriv_ne_top Q] with x hx
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans a.property.le) hx)]

theorem renyiMoment_map_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → Y) (hf : Measurable f) :
    renyiMoment a (P.map f) (Q.map f) ≤ renyiMoment a P Q := by
  by_cases ht : renyiMoment a P Q = ⊤
  · rw [ht]; exact le_top
  have hac : P ≪ Q := by
    by_contra h
    exact ht ((renyiMoment_eq_top_iff a P Q).mpr (Or.inl h))
  have hmom : (∫⁻ x, P.rnDeriv Q x ^ (a : ℝ) ∂Q) ≠ ⊤ := by
    simpa [renyiMoment_of_ac a P Q hac] using ht
  have hpow : Integrable (fun x => (P.rnDeriv Q x).toReal ^ (a : ℝ)) Q := by
    simpa only [ENNReal.toReal_rpow] using
      (integrable_toReal_of_lintegral_ne_top
        ((P.measurable_rnDeriv Q).pow_const (a : ℝ)).aemeasurable hmom)
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  rw [renyiMoment_of_ac a _ _ (hac.map hf), renyiMoment_of_ac a _ _ hac,
    lintegral_rnDeriv_rpow_eq, lintegral_rnDeriv_rpow_eq]
  rw [lintegral_map (by fun_prop) hf]
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((Q[(fun x => (P.rnDeriv Q x).toReal) |
        MeasurableSpace.comap f ‹MeasurableSpace Y›] x) ^ (a : ℝ)) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [toReal_rnDeriv_map hac hf] with x hx
      rw [hx]
    _ ≤ _ := lintegral_condExp_rpow_le hf.comap_le a.property.le
      Measure.integrable_toReal_rnDeriv (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hpow

theorem renyiDivergence_map_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → Y) (hf : Measurable f) :
    renyiDivergence a (P.map f) (Q.map f) ≤ renyiDivergence a P Q := by
  unfold renyiDivergence
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (renyiMoment_map_le a P Q f hf))
    (EReal.coe_nonneg.mpr (le_of_lt (inv_pos.mpr (sub_pos.mpr a.property))))
/-- The real likelihood ratio preserves the complete Rényi moment, even when the
moment is infinite. The observation space itself need not be countably generated. -/
theorem renyiMoment_map_likelihood (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    renyiMoment a (P.map (fun x => (P.rnDeriv Q x).toReal))
      (Q.map (fun x => (P.rnDeriv Q x).toReal)) = renyiMoment a P Q := by
  let f := fun x => (P.rnDeriv Q x).toReal
  have hf : Measurable f := (P.measurable_rnDeriv Q).ennreal_toReal
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hc : Q[f | MeasurableSpace.comap f inferInstance] = f :=
    condExp_of_stronglyMeasurable hf.comap_le (comap_measurable f).stronglyMeasurable
      Measure.integrable_toReal_rnDeriv
  change renyiMoment a (P.map f) (Q.map f) = _
  rw [renyiMoment_of_ac a _ _ (hac.map hf), renyiMoment_of_ac a _ _ hac,
    lintegral_rnDeriv_rpow_eq, lintegral_rnDeriv_rpow_eq, lintegral_map (by fun_prop) hf]
  apply lintegral_congr_ae
  filter_upwards [toReal_rnDeriv_map hac hf] with x hx
  rw [hc] at hx
  rw [hx]

/-- The likelihood statistic preserves Rényi divergence without a finite-moment assumption. -/
theorem renyiDivergence_map_likelihood (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    renyiDivergence a (P.map (fun x => (P.rnDeriv Q x).toReal))
      (Q.map (fun x => (P.rnDeriv Q x).toReal)) = renyiDivergence a P Q := by
  simp only [renyiDivergence, renyiMoment_map_likelihood a P Q hac]

end FormalDP
end

end

section

/-! Rényi contraction under a general Markov kernel, via its joint law and projection. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Keeping the original observation together with its randomized output loses no information. -/
theorem renyiMoment_compProd (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Kernel X Y) [IsMarkovKernel K] :
    renyiMoment a (P ⊗ₘ K) (Q ⊗ₘ K) = renyiMoment a P Q := by
  by_cases hac : P ≪ Q
  · rw [renyiMoment_of_ac a _ _ (hac.compProd_left K), renyiMoment_of_ac a _ _ hac]
    calc
      _ = ∫⁻ xy, (P.rnDeriv Q xy.1) ^ (a : ℝ) ∂(Q ⊗ₘ K) := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_left P Q K] with xy hxy
        rw [hxy]
      _ = _ := by
        rw [Measure.lintegral_compProd (by fun_prop)]
        simp
  · have hnot : ¬ P ⊗ₘ K ≪ Q ⊗ₘ K := fun h => hac (Measure.absolutelyContinuous_of_compProd h)
    simp [renyiMoment, hac, hnot]

theorem renyiDivergence_compProd (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Kernel X Y) [IsMarkovKernel K] :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ K) = renyiDivergence a P Q := by
  simp only [renyiDivergence, renyiMoment_compProd]

/-- General randomized data processing, including singular laws and infinite moments. -/
theorem renyiDivergence_kernel_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Kernel X Y) [IsMarkovKernel K] :
    renyiDivergence a (K ∘ₘ P) (K ∘ₘ Q) ≤ renyiDivergence a P Q := by
  have h := renyiDivergence_map_le a (P ⊗ₘ K) (Q ⊗ₘ K) Prod.snd measurable_snd
  change renyiDivergence a (P ⊗ₘ K).snd (Q ⊗ₘ K).snd ≤ _ at h
  simpa only [Measure.snd_compProd, renyiDivergence_compProd] using h
end FormalDP
end

end

section

/-! Product likelihood moments and invariance under measurable changes of coordinates. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem renyiMoment_measurableEquiv (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : X ≃ᵐ Y) :
    renyiMoment a (P.map e) (Q.map e) = renyiMoment a P Q := by
  letI : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  letI : IsProbabilityMeasure (Q.map e) := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  apply le_antisymm (renyiMoment_map_le a P Q e e.measurable)
  have h := renyiMoment_map_le a (P.map e) (Q.map e) e.symm e.symm.measurable
  simpa only [MeasurableEquiv.map_symm_map] using h

theorem rnDeriv_prod_of_ac (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] (hPQ : P ≪ Q) (hRS : R ≪ S) :
    (P.prod R).rnDeriv (Q.prod S) =ᵐ[Q.prod S]
      fun z => P.rnDeriv Q z.1 * R.rnDeriv S z.2 := by
  have hden : (Q.prod S).withDensity (fun z => P.rnDeriv Q z.1 * R.rnDeriv S z.2) = P.prod R := by
    rw [← prod_withDensity (P.measurable_rnDeriv Q) (R.measurable_rnDeriv S),
      Measure.withDensity_rnDeriv_eq P Q hPQ, Measure.withDensity_rnDeriv_eq R S hRS]
  rw [← hden]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

theorem renyiMoment_prod_of_ac (a : RenyiOrder) (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] (hPQ : P ≪ Q) (hRS : R ≪ S) :
    renyiMoment a (P.prod R) (Q.prod S) = renyiMoment a P Q * renyiMoment a R S := by
  rw [renyiMoment_of_ac a _ _ (hPQ.prod hRS), renyiMoment_of_ac a _ _ hPQ,
    renyiMoment_of_ac a _ _ hRS]
  calc
    _ = ∫⁻ z, (P.rnDeriv Q z.1) ^ (a : ℝ) * (R.rnDeriv S z.2) ^ (a : ℝ) ∂Q.prod S := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_prod_of_ac P Q R S hPQ hRS] with z hz
      rw [hz, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans a.property.le)]
    _ = _ := lintegral_prod_mul ((P.measurable_rnDeriv Q).pow_const (a : ℝ)).aemeasurable
      ((R.measurable_rnDeriv S).pow_const (a : ℝ)).aemeasurable
/-- Multiplication remains valid for singular laws and infinite moments because probability
likelihood moments are at least one, so no zero-times-infinity ambiguity occurs. -/
theorem renyiMoment_prod (a : RenyiOrder) (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    renyiMoment a (P.prod R) (Q.prod S) = renyiMoment a P Q * renyiMoment a R S := by
  by_cases hPQ : P ≪ Q
  · by_cases hRS : R ≪ S
    · exact renyiMoment_prod_of_ac a P Q R S hPQ hRS
    · have hr : renyiMoment a R S = ⊤ := (renyiMoment_eq_top_iff a R S).mpr (Or.inl hRS)
      have hp : renyiMoment a P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_renyiMoment a P Q))
      have h := renyiMoment_map_le a (P.prod R) (Q.prod S) Prod.snd measurable_snd
      simp only [Measure.map_snd_prod, measure_univ, one_smul, hr, top_le_iff] at h
      rw [h, hr, ENNReal.mul_top hp]
  · have hp : renyiMoment a P Q = ⊤ := (renyiMoment_eq_top_iff a P Q).mpr (Or.inl hPQ)
    have hr : renyiMoment a R S ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_renyiMoment a R S))
    have h := renyiMoment_map_le a (P.prod R) (Q.prod S) Prod.fst measurable_fst
    simp only [Measure.map_fst_prod, measure_univ, one_smul, hp, top_le_iff] at h
    rw [h, hp, ENNReal.top_mul hr]
end FormalDP
end

end

open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]
theorem measure_sq_le_renyiMoment_two (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q)
    {s : Set X} (hs : MeasurableSet s) :
    P s ^ 2 ≤ renyiMoment ⟨2, by norm_num⟩ P Q * Q s := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict s)
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (P.measurable_rnDeriv Q).aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have hmass : ∫⁻ x in s, P.rnDeriv Q x * 1 ∂Q = P s := by
    simpa using setLIntegral_rnDeriv_mul hac (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hs
  simp only [Pi.mul_apply, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmass] at h
  have hpow := pow_le_pow_left' h 2
  have hroot (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hroot, hroot] at hpow
  apply hpow.trans
  apply mul_le_mul_left
  rw [renyiMoment_of_ac _ _ _ hac]
  exact lintegral_mono' Measure.restrict_le_self le_rfl
end FormalDP
