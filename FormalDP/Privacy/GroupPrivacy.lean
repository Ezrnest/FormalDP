import FormalDP.Privacy.ZCDP
import FormalDP.Privacy.MixtureDensity.Density

/-!
# Group privacy along paths of unequal zCDP budgets

For two successive replacements, Hölder's inequality bounds the moment
through the intermediate law. The order can be chosen separately for
each target order. This adds the square roots of the two budgets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y]
    {P Q R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R]

/-- Factor the likelihood ratio through Q and change reference from R
to Q before applying Hölder. No reverse absolute continuity is needed. -/
theorem renyiMoment_through (hpq : P ≪ Q) (hqr : Q ≪ R)
    {a p q : ℝ} (ha : 1 < a) (hc : p.HolderConjugate q) :
    (∫⁻ y, P.rnDeriv R y ^ a ∂R) ≤
      (∫⁻ y, P.rnDeriv Q y ^ (a*p) ∂Q) ^ (1/p) *
      (∫⁻ y, Q.rnDeriv R y ^ ((a-1)*q + 1) ∂R) ^ (1/q) := by
  let f := fun y => P.rnDeriv Q y ^ a
  let g := fun y => Q.rnDeriv R y ^ (a-1)
  have hf : Measurable f := (P.measurable_rnDeriv Q).pow_const _
  have hg : Measurable g := (Q.measurable_rnDeriv R).pow_const _
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hc hf.aemeasurable hg.aemeasurable
  have hq := (Real.holderConjugate_iff.mp hc.symm).1
  have ha' := sub_pos.mpr ha
  have hq' := zero_lt_one.trans hq
  have he : (∫⁻ y, P.rnDeriv R y ^ a ∂R) = ∫⁻ y, f y * g y ∂Q := by
    rw [← lintegral_rnDeriv_mul hqr (f := fun y => f y * g y) (hf.mul hg).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) hpq] with y hy
    rw [← hy, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans ha).le]
    have ht : Q.rnDeriv R y ^ a = Q.rnDeriv R y ^ (a-1) * Q.rnDeriv R y := by
      simpa only [sub_add_cancel,ENNReal.rpow_one] using
        ENNReal.rpow_add_of_nonneg (x := Q.rnDeriv R y) (a-1) 1 ha'.le zero_le_one
    rw [ht]
    unfold f g
    ac_rfl
  have ht : (∫⁻ y, Q.rnDeriv R y ^ ((a-1)*q + 1) ∂R) = ∫⁻ y, g y ^ q ∂Q := by
    rw [← lintegral_rnDeriv_mul hqr (f := fun y => g y ^ q) (hg.pow_const q).aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one,
      ENNReal.rpow_one,ENNReal.rpow_mul,mul_comm]
  rw [he,ht]
  simp only [ENNReal.rpow_mul]
  exact hh

/-- Quadratic group privacy in square-root coordinates, for arbitrary
ordered pairs satisfying all the Rényi inequalities. -/
theorem zcdp_triangle {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ∀ a : RenyiOrder, renyiDivergence a P Q ≤ ((a : ℝ) * r^2 : ℝ))
    (h' : ∀ a : RenyiOrder, renyiDivergence a Q R ≤ ((a : ℝ) * s^2 : ℝ))
    (a : RenyiOrder) : renyiDivergence a P R ≤ ((a : ℝ) * (r+s)^2 : ℝ) := by
  rcases hr.eq_or_lt with rfl|hr
  · have he := measure_eq_of_renyi_two_le_zero P Q (by simpa using h renyiOrderTwo)
    simpa only [he,zero_add] using h' a
  rcases hs.eq_or_lt with rfl|hs
  · have he := measure_eq_of_renyi_two_le_zero Q R (by simpa using h' renyiOrderTwo)
    simpa only [he,add_zero] using h a
  let t := (a : ℝ) * r + ((a : ℝ) - 1) * s
  let p := t / ((a : ℝ) * r)
  let q := t / (((a : ℝ) - 1) * s)
  have ha := a.property
  have ha' := zero_lt_one.trans ha
  have hm := sub_pos.mpr ha
  have ht : 0 < t := by unfold t; positivity
  have hp : 1 < p := by
    unfold p
    rw [one_lt_div (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  have hc : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩
    rw [show p = t / _ from rfl,show q = t / _ from rfl,inv_div,inv_div,← add_div]
    exact div_self ht.ne'
  have hp' := zero_lt_one.trans hp
  have hq : 0 < q := by unfold q; positivity
  let b : RenyiOrder := ⟨(a:ℝ)*p,one_lt_mul_of_lt_of_le ha (le_of_lt hp)⟩
  let c : RenyiOrder := ⟨((a:ℝ)-1)*q+1,lt_add_of_pos_left _ (by positivity)⟩
  obtain ⟨hpq,hb⟩ := (renyiDivergence_le_iff_ac_integral b P Q _).mp (h b)
  obtain ⟨hqr,hd⟩ := (renyiDivergence_le_iff_ac_integral c Q R _).mp (h' c)
  rw [renyiDivergence_le_iff_ac_integral]
  refine ⟨hpq.trans hqr,(renyiMoment_through hpq hqr ha hc).trans ?_⟩
  apply le_trans (mul_le_mul' (ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / p))
    (ENNReal.rpow_le_rpow hd (by positivity : 0 ≤ 1 / q)))
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul,← Real.exp_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply le_of_eq
  congr 2
  simp only [b,c]
  field_simp
  unfold p q t
  field_simp
  ring

/-- Change a finite subset of coordinates of a dependent product.
The cost only involves these coordinates, even for an infinite index set. -/
theorem zcdp_coordinates {I : Type*} {D : I → Type*}
    (K : (∀ i, D i) → Measure Y) [∀ x, IsProbabilityMeasure (K x)] (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i (x y : ∀ j, D j), x i ≠ y i → (∀ j, j ≠ i → x j = y j) →
      ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * (r i)^2 : ℝ))
    (x y : ∀ j, D j) (S : Finset I) (he : ∀ j ∉ S, x j = y j)
    (a : RenyiOrder) :
    renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * (∑ i ∈ S, r i)^2 : ℝ) := by
  classical
  let z (T : Finset I) : ∀ i, D i := fun i => if i ∈ T then y i else x i
  have ht (T : Finset I) : ∀ b : RenyiOrder,
      renyiDivergence b (K x) (K (z T)) ≤ ((b : ℝ) * (∑ i ∈ T, r i)^2 : ℝ) := by
    induction T using Finset.induction_on with
    | empty =>
      intro b
      simp [z,renyiDivergence_self]
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi,add_comm]
      apply zcdp_triangle (Finset.sum_nonneg fun i _ => hr i) (hr i) ih
      have hh (j) (hj : j ≠ i) : z T j = z (insert i T) j := by simp [z,hj]
      by_cases hx : z T i = z (insert i T) i
      · have hu : z T = z (insert i T) := funext fun j => by
          by_cases hj : j = i
          · exact hj.symm ▸ hx
          · exact hh j hj
        intro b
        rw [hu,renyiDivergence_self]
        exact EReal.coe_nonneg.mpr (mul_nonneg (zero_lt_one.trans b.property).le (sq_nonneg _))
      exact h i _ _ hx hh
  have hu : z S = y := funext fun j => by
    by_cases hj : j ∈ S
    · simp [z,hj]
    · simp [z,hj,he j hj]
  simpa only [hu] using ht S a

variable {X : Type*} [MeasurableSpace X] {n : ℕ} {ρ : ℝ}

theorem IsZCDP.group_on (M : Mechanism X Y n) (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (x y : Dataset X n) (S : Finset (Fin n)) (he : ∀ j ∉ S, x j = y j) (a : RenyiOrder) :
    renyiDivergence a (M.kernel x) (M.kernel y) ≤ ((a : ℝ) * ((S.card : ℝ)^2 * ρ) : ℝ) := by
  have hh := zcdp_coordinates M.kernel (fun _ => Real.sqrt ρ) (fun _ => Real.sqrt_nonneg _)
    (fun j x y hj he a => by rw [Real.sq_sqrt hρ]; exact h x y ⟨j,hj,he⟩ a) x y S he a
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_pow,Real.sq_sqrt hρ] using hh

theorem IsZCDP.group (M : Mechanism X Y n) (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (x y : Dataset X n) (a : RenyiOrder) :
    renyiDivergence a (M.kernel x) (M.kernel y) ≤ ((a : ℝ) * ((n : ℝ)^2 * ρ) : ℝ) := by
  simpa using h.group_on M hρ x y Finset.univ (by simp) a

end FormalDP
end
