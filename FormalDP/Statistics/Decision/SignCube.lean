import FormalDP.Statistics.Decision.Risk
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Small balls and decision risk on a sign cube

For any single reference experiment there is a vertex for which
accurate recovery is exponentially unlikely. Transfer that event
bound to the actual law to obtain a lower bound for squared loss.
The observation and decision spaces may differ.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace SignCube

variable {p : ℕ} {a : ℝ}

def sign (a : ℝ) (s : Bool) := if s then a else -a

def vertex (a : ℝ) (s : Fin p → Bool) : E p := WithLp.toLp 2 fun i => sign a (s i)

theorem norm_sq (a : ℝ) (s : Fin p → Bool) : ‖vertex a s‖^2 = (p:ℝ)*a^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs (i) : (vertex a s i)^2 = a^2 := by simp [vertex,sign]
  simp [hs]

private theorem coordinate (ha : 0 < a) (x : ℝ) :
    (∑ s : Bool, Real.exp (-((x-sign a s)^2 / a^2))) ≤ 2 * Real.exp (-(1/4)) := by
  have hh (t : ℝ) : Real.exp (-(t^2 / a^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simp [div_nonneg (sq_nonneg t) (sq_nonneg a)])
  have ht (t : ℝ) (h : a^2 ≤ t^2) : Real.exp (-(t^2 / a^2)) ≤ 1/2 := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ((one_le_div (by positivity)).mpr h))) ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  rw [Fintype.sum_bool,show sign a true = a from rfl,show sign a false = -a from rfl]
  rcases le_total 0 x with hx|hx
  · linarith [hh (x-a),ht (x - -a) (by nlinarith),Real.add_one_le_exp (-(1/4))]
  · linarith [ht (x-a) (by nlinarith),hh (x - -a),Real.add_one_le_exp (-(1/4))]

theorem exponential_sum (ha : 0 < a) (x : E p) :
    (∑ s : Fin p → Bool, Real.exp (-(‖x-vertex a s‖^2 / a^2))) ≤
      2^p * Real.exp (-(p:ℝ)/4) := by
  let f (i : Fin p) (b : Bool) := Real.exp (-((x i - sign a b)^2 / a^2))
  have he (s : Fin p → Bool) :
      Real.exp (-(‖x-vertex a s‖^2 / a^2)) = ∏ i, f i (s i) := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_div,← Finset.sum_neg_distrib,Real.exp_sum]
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun i _ => coordinate ha (x i))).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← Real.exp_nat_mul]
  congr 2
  ring

variable {Y : Type*} [MeasurableSpace Y] {T : Y → E p}
    (Q : Measure Y) [IsProbabilityMeasure Q]

def success (T : Y → E p) (a : ℝ) (s : Fin p → Bool) : Set Y :=
  {y | ‖T y - vertex a s‖^2 ≤ (p:ℝ)*a^2/16}

theorem measurable_success (hT : Measurable T) (a : ℝ) (s : Fin p → Bool) :
    MeasurableSet (success T a s) :=
  measurableSet_le (by fun_prop) measurable_const

theorem small_ball (ha : 0 < a) (hT : Measurable T) :
    ∃ s, Q.real (success T a s) ≤ Real.exp (-3*(p:ℝ)/16) := by
  let f (s : Fin p → Bool) := (success T a s).indicator (fun _ => (1:ℝ))
  have hi (s) : Integrable (f s) Q :=
    (integrable_const _).indicator (measurable_success hT a s)
  have he (s) : (∫ y, f s y ∂Q) = Q.real (success T a s) := by
    rw [show f s = _ from rfl,integral_indicator_const _ (measurable_success hT a s),
      smul_eq_mul,mul_one]
  have hu (y : Y) : (∑ s, f s y) ≤ 2^p * Real.exp (-3*(p:ℝ)/16) := by
    have hh (s) : f s y ≤
        Real.exp ((p:ℝ)/16) * Real.exp (-(‖T y - vertex a s‖^2 / a^2)) := by
      unfold f
      by_cases h : y ∈ success T a s
      · rw [Set.indicator_of_mem h,← Real.exp_add,Real.one_le_exp_iff]
        change ‖T y - vertex a s‖^2 ≤ (p:ℝ)*a^2/16 at h
        have ht := (div_le_iff₀ (show 0 < a^2 by positivity)).mpr
          (show ‖T y - vertex a s‖^2 ≤ (p:ℝ)/16*a^2 by linarith)
        linarith
      · rw [Set.indicator_of_notMem h]
        positivity
    refine le_trans (Finset.sum_le_sum fun s _ => hh s) ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (exponential_sum ha (T y)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hh := integral_mono (integrable_finsetSum _ fun s _ => hi s)
    (integrable_const _) hu
  rw [integral_finsetSum _ fun s _ => hi s,integral_const,probReal_univ,one_smul] at hh
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun s _ => (h s).trans_eq (he s).symm)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hlt
  exact not_lt_of_ge hh hlt

/-- Small probability under the reference still leaves failure
probability at least 1/4 under some vertex-specific experiment. -/
theorem failure (P : (Fin p → Bool) → Measure Y) [∀ s, IsProbabilityMeasure (P s)]
    (hp : 24 ≤ p) (ha : 0 < a) (hT : Measurable T)
    (h : ∀ s A, MeasurableSet A →
      (P s).real A ≤ 1/2 + Real.exp ((p:ℝ)/16) * Q.real A) :
    ∃ s, 1/4 ≤ (P s).real (success T a s)ᶜ := by
  obtain ⟨s,hs⟩ := small_ball Q ha hT
  have he := mul_le_mul_of_nonneg_left hs (Real.exp_pos ((p:ℝ)/16)).le
  rw [← Real.exp_add,show (p:ℝ)/16 + -3*p/16 = -(p/8:ℝ) by ring,Real.exp_neg] at he
  have hv : (Real.exp ((p:ℝ)/8))⁻¹ ≤ 1/4 := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hp' : (24:ℝ) ≤ p := by exact_mod_cast hp
    linarith [Real.add_one_le_exp ((p:ℝ)/8)]
  refine ⟨s,?_⟩
  rw [measureReal_compl (measurable_success hT a s),probReal_univ]
  linarith [h s _ (measurable_success hT a s)]

/-- A decision may take values in a larger space. It suffices that
the loss dominate the squared error of its p-dimensional projection. -/
theorem risk (P : (Fin p → Bool) → Measure Y) [∀ s, IsProbabilityMeasure (P s)]
    (hp : 24 ≤ p) (ha : 0 < a) (hT : Measurable T)
    (h : ∀ s A, MeasurableSet A →
      (P s).real A ≤ 1/2 + Real.exp ((p:ℝ)/16) * Q.real A)
    (L : (Fin p → Bool) → Y → ℝ)
    (hl : ∀ s y, ‖T y - vertex a s‖^2 ≤ L s y) :
    ∃ s, ENNReal.ofReal ((p:ℝ)*a^2/64) ≤ ∫⁻ y, ENNReal.ofReal (L s y) ∂P s := by
  obtain ⟨s,hs⟩ := failure Q P hp ha hT h
  refine ⟨s,?_⟩
  let A := (success T a s)ᶜ
  let d := (p:ℝ)*a^2/16
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : MeasurableSet A := (measurable_success hT a s).compl
  calc
    _ ≤ ENNReal.ofReal (d * (P s).real A) := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (p:ℝ)*a^2/64 = d*(1/4) by unfold d; ring]
      exact mul_le_mul_of_nonneg_left hs hd
    _ = ∫⁻ y in A, ENNReal.ofReal d ∂P s := by
      rw [setLIntegral_const,ENNReal.ofReal_mul hd,Measure.real,ENNReal.ofReal_toReal
        (measure_ne_top (P s) _)]
    _ ≤ _ := by
      rw [← lintegral_indicator hm]
      apply lintegral_mono
      exact Set.indicator_le (fun y hy => ENNReal.ofReal_le_ofReal
        ((le_of_not_ge (show ¬ ‖T y - vertex a s‖^2 ≤ d from hy)).trans (hl s y)))

end SignCube
end FormalDP
end
