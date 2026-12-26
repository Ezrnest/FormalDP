import FormalDP.Privacy.RenyiFiltration
import FormalDP.Probability.IndependentRecords
import FormalDP.Privacy.MixtureDensity.Density

/-!
# Testing events along replacement paths

The square root of the negative log of an event probability can
increase by at most √ρ per private replacement. Optimization of the
Rényi order is performed before composing along the path.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set Y} {ρ b : ℝ}

private theorem renyi_event_step {r : ℝ} (hr : 0 < r)
    (h : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * r^2 : ℝ))
    (hb : 0 < b) (hp : ENNReal.ofReal (Real.exp (-b^2)) ≤ P s) :
    ENNReal.ofReal (Real.exp (-(b + r)^2)) ≤ Q s := by
  let a : RenyiOrder := ⟨1 + b / r, lt_add_of_pos_right _ (by positivity)⟩
  have ha : 0 < (a : ℝ) := zero_lt_one.trans a.property
  have hm := (renyiDivergence_le_iff_moment a P Q _).mp (h a)
  have he := hp.trans (renyiMoment_event_le a P Q ENNReal.ofReal_ne_top hm s)
  let d := ((a : ℝ) - 1) * ((a : ℝ) * r^2)
  have hc : ENNReal.ofReal (Real.exp d) ^ (1 / (a : ℝ)) = ENNReal.ofReal (Real.exp (b * r)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    unfold d
    rw [show (a : ℝ) - 1 = b / r by simp [a]]
    field_simp
  have hq : 1 / Real.conjExponent (a : ℝ) = b / (b+r) := by
    unfold Real.conjExponent
    rw [show (a : ℝ) - 1 = b / r by simp [a]]
    change 1 / ((1 + b / r) / (b / r)) = _
    field_simp
    ring
  rw [hc,hq] at he
  by_contra! hlt
  have hh := he.trans_lt (ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_rpow hlt (by positivity)))
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show b * r + -(b + r)^2 * (b / (b + r)) = -b^2 by field_simp; ring] at hh
  exact lt_irrefl _ hh

/-- Event form of the all-order Rényi bound. The threshold may equal one. -/
theorem zcdp_event_lower (hρ : 0 ≤ ρ)
    (h : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * ρ : ℝ))
    (hb : 0 ≤ b) (hp : ENNReal.ofReal (Real.exp (-b^2)) ≤ P s) :
    ENNReal.ofReal (Real.exp (-(b + Real.sqrt ρ)^2)) ≤ Q s := by
  rcases hρ.eq_or_lt with rfl|hr
  · have he := measure_eq_of_renyi_two_le_zero P Q (by simpa using h renyiOrderTwo)
    simpa [he] using hp
  have he : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * (Real.sqrt ρ)^2 : ℝ) :=
    fun a => by rw [Real.sq_sqrt hr.le]; exact h a
  have hcont : Continuous (fun x : ℝ =>
      ENNReal.ofReal (Real.exp (-(x + Real.sqrt ρ)^2))) := ENNReal.continuous_ofReal.comp (by fun_prop)
  apply le_of_tendsto (hcont.continuousWithinAt (x := b) (s := Set.Ioi b))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : b < x := hx
  refine renyi_event_step (Real.sqrt_pos.mpr hr) he (hb.trans_lt hx') (le_trans ?_ hp)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hb hx'.le _)))

theorem IsZCDP.event_lower_all {n : ℕ} (M : Mechanism X Y n) (h : IsZCDP M ρ)
    (hρ : 0 ≤ ρ) (A B : Dataset X n) (hb : 0 ≤ b)
    (hp : ENNReal.ofReal (Real.exp (-b^2)) ≤ M.kernel A s) :
    ENNReal.ofReal (Real.exp (-(b + n * Real.sqrt ρ)^2)) ≤ M.kernel B s := by
  have ht (k : ℕ) : ENNReal.ofReal (Real.exp (-(b + k * Real.sqrt ρ)^2)) ≤
      M.kernel (replacementPath A B k) s := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact zcdp_event_lower hρ
        ((isZCDP_iff_atMostOneChange M ρ hρ).mp h _ _ (replacementPath_step A B k))
        (by positivity) ih
  simpa only [replacementPath_length] using ht n

/-- Testing cost obtained by starting the path at probability one half. -/
def testingMass (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(Real.sqrt (Real.log 2) + d)^2))

theorem testingMass_pos (d : ℝ) : 0 < testingMass d :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem testingMass_zero : testingMass 0 = 1 / 2 := by
  rw [testingMass, add_zero, Real.sq_sqrt (Real.log_nonneg (by norm_num)), Real.exp_neg,
    Real.exp_log (by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem testingMass_le_half {d : ℝ} (hd : 0 ≤ d) : testingMass d ≤ 1 / 2 := by
  rw [← testingMass_zero]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hd _) _)))

/-- A common event comparison for deterministic inputs implies a
testing lower bound after arbitrary randomization of either input. -/
theorem kernel_testing_lower (K : Kernel X Y) [IsMarkovKernel K]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℝ} (hd : 0 ≤ d) (hs : MeasurableSet s)
    (h : ∀ x y, (1 / 2 : ℝ≥0∞) ≤ K x s → testingMass d ≤ K y s) :
    testingMass d ≤ (ν.bind K) s + (μ.bind K) sᶜ := by
  by_cases hx : ∃ x, (1 / 2 : ℝ≥0∞) ≤ K x s
  · obtain ⟨x,hx⟩ := hx
    refine le_trans ?_ le_self_add
    rw [Measure.bind_apply hs K.aemeasurable]
    simpa only [lintegral_const,measure_univ,mul_one] using
      lintegral_mono (μ := ν) (fun y => h x y hx)
  · push Not at hx
    refine (testingMass_le_half hd).trans (le_trans ?_ le_add_self)
    have hhalf : (μ.bind K) s ≤ 1 / 2 := by
      rw [Measure.bind_apply hs K.aemeasurable]
      exact lintegral_le_const (Filter.Eventually.of_forall fun x => (hx x).le)
    by_contra! hlt
    have hh := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hhalf hlt
    rw [measure_add_measure_compl hs, measure_univ, ← ENNReal.add_div] at hh
    norm_num [ENNReal.div_self] at hh

theorem IsZCDP.testing_lower {n : ℕ} (M : Mechanism X Y n) (h : IsZCDP M ρ)
    (hρ : 0 ≤ ρ) (μ ν : Measure (Dataset X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : MeasurableSet s) :
    testingMass (n * Real.sqrt ρ) ≤ (ν.bind M.kernel) s + (μ.bind M.kernel) sᶜ := by
  refine kernel_testing_lower _ μ ν (by positivity) hs fun A B hh =>
    h.event_lower_all M hρ A B (Real.sqrt_nonneg _) ?_
  simpa only [testingMass,add_zero] using testingMass_zero.le.trans hh

section Federation
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {n : ι → ℕ} {r : ι → ℝ}
variable (K : Kernel ((i : ι) → Dataset (E i) (n i)) Y) [IsMarkovKernel K]
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i (x y : (j : ι) → Dataset (E j) (n j)), Adjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
      ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * r i : ℝ))
include hr hK

omit [Fintype ι] in
/-- Only sites where the input can change contribute to the cost.
No product structure of the release is used. -/
theorem federated_event_lower_on (x y : (i : ι) → Dataset (E i) (n i))
    (A : Finset ι) (ha : ∀ i ∉ A, x i = y i) (hb : 0 ≤ b)
    (hp : ENNReal.ofReal (Real.exp (-b^2)) ≤ K x s) :
    ENNReal.ofReal (Real.exp (-(b + ∑ i ∈ A, n i * Real.sqrt (r i))^2)) ≤ K y s := by
  let z (S : Finset ι) : (i : ι) → Dataset (E i) (n i) := fun i => if i ∈ S then y i else x i
  have ht (S : Finset ι) :
      ENNReal.ofReal (Real.exp (-(b + ∑ i ∈ S, n i * Real.sqrt (r i))^2)) ≤ K (z S) s := by
    induction S using Finset.induction_on with
    | empty => simpa [z] using hp
    | @insert i S hi ih =>
      have hu : Measurable (Function.update (z S) i) :=
        (measurable_dependent_update i).comp (measurable_id.prodMk measurable_const)
      let M : Mechanism (E i) Y (n i) :=
        ⟨K.comap (Function.update (z S) i) hu, inferInstance⟩
      have hm : IsZCDP M (r i) := by
        intro A B h a
        apply hK i (Function.update (z S) i A) (Function.update (z S) i B)
        · simpa only [Function.update_self] using h
        · intro j hj
          simp [Function.update_of_ne hj]
      have hxy : Function.update (z S) i (y i) = z (insert i S) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [z]
        · simp [z,h]
      rw [Finset.sum_insert hi,add_comm ((n i : ℝ) * _),← add_assoc,← hxy]
      exact hm.event_lower_all M (hr i) (z S i) (y i) (by positivity)
        (by simpa only [M,Kernel.comap_apply,Function.update_eq_self] using ih)
  have he : z A = y := by
    funext i
    by_cases hi : i ∈ A
    · exact ite_eq_left hi
    · exact (ite_eq_right hi).trans (ha i hi)
  exact he ▸ ht A

/-- Site-specific costs add on the square-root scale along a full
replacement path. -/
theorem federated_event_lower (x y : (i : ι) → Dataset (E i) (n i)) (hb : 0 ≤ b)
    (hp : ENNReal.ofReal (Real.exp (-b^2)) ≤ K x s) :
    ENNReal.ofReal (Real.exp (-(b + ∑ i, n i * Real.sqrt (r i))^2)) ≤ K y s :=
  federated_event_lower_on K hr hK x y Finset.univ (by simp) hb hp

/-- The output kernel factors through the sites with both a positive
budget and a nonempty sample, without any restriction on the other inputs. -/
theorem federated_eq_of_agree (x y : (i : ι) → Dataset (E i) (n i))
    (ha : ∀ i, 0 < n i → 0 < r i → x i = y i) : K x = K y := by
  let A := Finset.univ.filter fun i => n i = 0 ∨ r i = 0
  have he (i) (hi : i ∉ A) : x i = y i := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact ha i (Nat.pos_of_ne_zero hi.1) (lt_of_le_of_ne (hr i) (Ne.symm hi.2))
  have hsum : ∑ i ∈ A, n i * Real.sqrt (r i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h|h <;> simp [h]
  have hl (u v : (i : ι) → Dataset (E i) (n i)) (hu : ∀ i ∉ A, u i = v i)
      (s : Set Y) : K u s ≤ K v s := by
    by_cases h : K u s = 0
    · simp [h]
    have hp := ENNReal.toReal_pos h (measure_ne_top (K u) s)
    have hq : (K u s).toReal ≤ 1 := measureReal_le_one
    let a := Real.sqrt (-Real.log (K u s).toReal)
    have hf : ENNReal.ofReal (Real.exp (-a^2)) = K u s := by
      rw [show a = Real.sqrt _ from rfl, Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hp.le hq)),
        neg_neg, Real.exp_log hp, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa only [hsum, add_zero, hf] using federated_event_lower_on K hr hK u v A hu
      (show 0 ≤ a from Real.sqrt_nonneg _) hf.le
  exact Measure.ext fun s _ => le_antisymm (hl x y he s) (hl y x (fun i hi => (he i hi).symm) s)

theorem federated_testing_lower (μ ν : Measure ((i : ι) → Dataset (E i) (n i)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hs : MeasurableSet s) :
    testingMass (∑ i, n i * Real.sqrt (r i)) ≤ (ν.bind K) s + (μ.bind K) sᶜ := by
  refine kernel_testing_lower _ μ ν (by positivity) hs fun A B hh =>
    federated_event_lower K hr hK A B (Real.sqrt_nonneg _) ?_
  simpa only [testingMass,add_zero] using testingMass_zero.le.trans hh

end Federation

end FormalDP
end
