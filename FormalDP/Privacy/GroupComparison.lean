import FormalDP.Privacy.GroupPrivacy
import FormalDP.Probability.CouplingCost

/-!
# Comparing events after randomized replacements

On pairs with square-root budget at most t, use the order-two moment.
Larger replacements are charged at cost divided by t. Only a first
moment of the cost is needed for mixtures of inputs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {b r t : ℝ} {S : Set Y}

theorem renyi_event_comparison (hr : 0 ≤ r) (ht : 0 < t)
    (h : renyiDivergence renyiOrderTwo P Q ≤ ((2:ℝ) * r^2 : ℝ)) (hS : MeasurableSet S) :
    P.real S ≤ 1/4 + Real.exp (2*t^2) * Q.real S + r/t := by
  by_cases hh : r ≤ t
  · have hac := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo P Q _).mp h).1
    have hm : renyiMoment renyiOrderTwo P Q ≤ ENNReal.ofReal (Real.exp (2*t^2)) := by
      apply le_trans ((renyiDivergence_le_iff_moment renyiOrderTwo P Q _).mp h)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      change ((2:ℝ)-1) * (2*r^2) ≤ 2*t^2
      nlinarith
    have hq := (measure_sq_le_renyiMoment_two P Q hac hS).trans (mul_le_mul_left hm (Q S))
    have hu := ENNReal.toReal_mono (by finiteness) hq
    rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
    change (P.real S)^2 ≤ _ * Q.real S at hu
    linarith [sq_nonneg (P.real S - 1/2),div_nonneg hr ht.le]
  · have hv : 1 ≤ r/t := (one_le_div ht).mpr (le_of_not_ge hh)
    exact measureReal_le_one.trans (hv.trans (le_add_of_nonneg_left (by positivity)))

theorem kernel_event_real (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X)
    (hS : MeasurableSet S) :
    (μ.bind K).real S = ∫ x, (K x).real S ∂μ := by
  rw [Measure.real,Measure.bind_apply hS K.measurable.aemeasurable]
  exact (integral_toReal (K.measurable_coe hS).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

theorem HasCostCoupling.event {μ ν : Measure X} {c : X → X → ℝ}
    (h : HasCostCoupling μ ν c b) (hc : ∀ x y, 0 ≤ c x y)
    (K : Kernel X Y) [IsMarkovKernel K]
    (hp : ∀ x y, renyiDivergence renyiOrderTwo (K x) (K y) ≤ ((2:ℝ) * (c x y)^2 : ℝ))
    (ht : 0 < t) (hS : MeasurableSet S) :
    (μ.bind K).real S ≤ 1/4 + Real.exp (2*t^2) * (ν.bind K).real S + b/t := by
  obtain ⟨R,hR,rfl,rfl,hi,he⟩ := h
  let f (x : X) := (K x).real S
  have hm : Measurable f := (K.measurable_coe hS).ennreal_toReal
  have hi' {g : X × X → X} (hg : Measurable g) : Integrable (fun z => f (g z)) R :=
    Integrable.of_bound (hm.comp hg).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hc' := (hi' measurable_snd).const_mul (Real.exp (2*t^2))
  have hd : Integrable (fun z => 1/4 + Real.exp (2*t^2) * f z.2) R :=
    (integrable_const (1/4 : ℝ)).add hc'
  have hu := integral_mono (hi' measurable_fst) (hd.add (hi.div_const t))
    (fun z => renyi_event_comparison (hc z.1 z.2) ht (hp z.1 z.2) hS)
  simp only [Pi.add_apply] at hu
  rw [integral_add hd (hi.div_const t),integral_add (integrable_const _) hc',
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_div] at hu
  rw [kernel_event_real _ _ hS,kernel_event_real _ _ hS,
    integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact hu.trans (add_le_add_right (div_le_div_of_nonneg_right he ht.le) _)

end FormalDP
end
