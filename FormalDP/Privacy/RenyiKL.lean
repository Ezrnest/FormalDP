import FormalDP.Privacy.RelationZCDP
import FormalDP.Probability.BinaryTesting
import FormalDP.Probability.KernelKL

/-!
# From Rényi privacy to KL divergence and binary tests

A uniform bound passes through a common randomization before taking the
limit in the order. A random path length instead incurs its second moment
under the chosen coupling.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Topology
namespace FormalDP

private theorem klFun_le_power {x a : ℝ} (hx : 0 ≤ x) (ha : 1 < a) (c : ℝ) :
    klFun x ≤ (x ^ a / Real.exp ((a - 1) * c) - x) / (a - 1) + (c - 1) * x + 1 := by
  have ht : 0 < a - 1 := sub_pos.mpr ha
  rcases hx.eq_or_lt with h | hp
  · simp [← h, klFun_zero, Real.zero_rpow (zero_lt_one.trans ha).ne']
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log x * (a - 1) - (a - 1) * c)) hp.le
  rw [Real.exp_sub, ← Real.rpow_def_of_pos hp, ← mul_div_assoc, mul_comm x (x ^ (a - 1)),
    ← Real.rpow_add_one hp.ne', sub_add_cancel] at h
  rw [klFun_apply, ← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith

variable {Y : Type*} [MeasurableSpace Y]
variable {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Any finite upper bound at any order greater than one also bounds KL. -/
theorem klDiv_le_of_renyi_bound (a : RenyiOrder) {c : ℝ}
    (h : renyiDivergence a P Q ≤ (c : EReal)) :
    klDiv P Q ≤ ENNReal.ofReal c := by
  obtain ⟨hac, hm⟩ := (renyiDivergence_le_iff_ac_integral a P Q c).mp h
  let r := fun y => (P.rnDeriv Q y).toReal
  let R := fun y => (P.rnDeriv Q y ^ (a : ℝ)).toReal
  let t := (a : ℝ) - 1
  let C := Real.exp (t * c)
  have ht : 0 < t := sub_pos.mpr a.property
  have hC : 0 < C := Real.exp_pos _
  have hR := ((P.measurable_rnDeriv Q).pow_const (a : ℝ)).aemeasurable (μ := Q)
  have hRi : Integrable R Q := integrable_toReal_of_lintegral_ne_top hR
    (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hri : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ y, r y ∂Q = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  have hR1 : ∫ y, R y ∂Q ≤ C := by
    have hfin : ∀ᵐ y ∂Q, P.rnDeriv Q y ^ (a : ℝ) < ∞ :=
      (Measure.rnDeriv_lt_top P Q).mono fun _ hy =>
        ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans a.property.le) hy.ne
    change ∫ y, (P.rnDeriv Q y ^ (a : ℝ)).toReal ∂Q ≤ C
    rw [integral_toReal hR hfin]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal hC.le)
  let g := fun y => (R y / C - r y) / t + (c - 1) * r y + 1
  have hg (y) : klFun (r y) ≤ g y := by
    simpa only [g, R, r, C, t, ENNReal.toReal_rpow] using
      klFun_le_power (x := r y) ENNReal.toReal_nonneg a.property c
  have hg0 : 0 ≤ᵐ[Q] g :=
    Filter.Eventually.of_forall fun y => (klFun_nonneg ENNReal.toReal_nonneg).trans (hg y)
  have h₁ : Integrable (fun y => (R y / C - r y) / t) Q :=
    ((hRi.div_const C).sub hri).div_const t
  have h₂ := hri.const_mul (c - 1)
  have hgi : Integrable g Q := (h₁.add h₂).add (integrable_const _)
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hg y)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hg0]
  apply ENNReal.ofReal_le_ofReal
  unfold g
  have h₃ : Integrable (fun y => (R y / C - r y) / t + (c - 1) * r y) Q := h₁.add h₂
  rw [integral_add h₃ (integrable_const _), integral_add h₁ h₂, integral_div,
    integral_sub (hRi.div_const C) hri, integral_div, integral_const_mul, hr1,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hC).mpr hR1)) ht.le]

/-- Letting the Rényi order decrease to one removes the order factor exactly. -/
theorem klDiv_le_of_zcdp {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (h : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ)) :
    klDiv P Q ≤ ENNReal.ofReal ρ := by
  have ht : Filter.Tendsto (fun a : ℝ => a * ρ) (𝓝[>] 1) (𝓝 ρ) := by
    simpa [Pi.mul_def] using (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.mul (continuous_const (y := ρ))).tendsto (1 : ℝ)) (s := Set.Ioi 1))
  apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact klDiv_le_of_renyi_bound ⟨a, ha⟩ (h ⟨a, ha⟩)

variable {X : Type*} [MeasurableSpace X] {ρ : ℝ} {R : X → X → Prop}
    {K : Kernel X Y} [IsMarkovKernel K]

theorem IsZCDPKernel.klDiv_le (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ)
    {x y : X} (hxy : R x y) : klDiv (K x) (K y) ≤ ENNReal.ofReal ρ :=
  klDiv_le_of_zcdp hρ (h x y hxy)

theorem IsZCDPKernel.testing_lower (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ)
    {x y : X} (hxy : R x y) {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-ρ) / 2) ≤ K x sᶜ + K y s :=
  BinaryTesting.bretagnolleHuber_event hρ (h.klDiv_le hρ hxy) hs

/-- Mixing both inputs over their product law preserves a uniform
Rényi bound. Neither input law needs a product structure. -/
theorem klDiv_bind_le_of_uniform_zcdp (K : Kernel X Y) [IsMarkovKernel K] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * c : ℝ))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (μ.bind K) (ν.bind K) ≤ ENNReal.ofReal c := by
  refine klDiv_le_of_zcdp hc (fun a => ?_)
  have h₁ := measurePreserving_fst (μ := μ) (ν := ν)
  have h₂ := measurePreserving_snd (μ := μ) (ν := ν)
  have hm := renyiDivergence_mixture_le a (μ.prod ν)
    (K.comap Prod.fst h₁.measurable) (K.comap Prod.snd h₂.measurable)
    ((a : ℝ) * c) (fun z => h z.1 z.2 a)
  have hp : μ.bind K = (μ.prod ν).bind (K.comap Prod.fst h₁.measurable) := by
    have e := Measure.bind_map h₁.aemeasurable K.aemeasurable
    rw [h₁.map_eq] at e
    exact e
  have hq : ν.bind K = (μ.prod ν).bind (K.comap Prod.snd h₂.measurable) := by
    have e := Measure.bind_map h₂.aemeasurable K.aemeasurable
    rw [h₂.map_eq] at e
    exact e
  rw [hp, hq]
  exact hm

/-- Same mechanism class, laws and events as FormalDP.IsZCDP.testing_lower. -/
theorem IsZCDP.testing_lower_exp {n : ℕ} {ρ : ℝ} (M : Mechanism X Y n) (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (μ ν : Measure (Dataset X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-((n : ℝ)^2 * ρ)) / 2) ≤
      (ν.bind M.kernel) s + (μ.bind M.kernel) sᶜ := by
  rw [add_comm]
  exact BinaryTesting.bretagnolleHuber_event (by positivity)
    (klDiv_bind_le_of_uniform_zcdp M.kernel (by positivity) (h.group M hρ) μ ν) hs

/-- Strict gain over FormalDP.testingMass whenever the total cost is positive. -/
theorem testingMass_lt_exp (d : ℝ) (hd : 0 < d) :
    testingMass d < ENNReal.ofReal (Real.exp (-(d^2)) / 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [testingMass, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    show Real.exp (-(d^2)) / 2 = Real.exp (-(d^2) - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)], Real.exp_lt_exp]
  nlinarith [Real.sq_sqrt hlog.le, mul_pos (Real.sqrt_pos.mpr hlog) hd]

end FormalDP
end
