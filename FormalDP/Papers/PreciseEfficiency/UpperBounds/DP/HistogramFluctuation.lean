import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Chebyshev
import FormalDP.Probability.BoundedDifference
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramInput

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramFluctuation

The fluctuation term of `eq:ambient-histogram-mgf`.  For the finite measurable
partition `f : X → Option (Fin d)` (so the number of cells is
`d + 1 = Fintype.card (Option (Fin d))`, the manuscript's `d_m`) and the center
cell probabilities `p c = P₀(f ⁻¹' {c})`, the manuscript sets

  `F_{n,m}(S) = (γ/2) ∑_c |N_c(S) - n p_c|`,

where `N_c(S)` is the number of records of `S` in cell `c`.  Both displays of
`eq:ambient-histogram-mgf` are proved here:

* `integral_histogramFluctuation_le`: `E F_{n,m} ≤ (γ/2) √(d_m n)`, by
  Cauchy–Schwarz in the cells together with the exact Bernoulli variance
  `Var[N_c] = n p_c (1 - p_c)` of a cell count;
* `cgf_histogramFluctuation`: `log E e^{t(F_{n,m} - E F_{n,m})} ≤ t² n γ²/8`
  for `t ≥ 0`, obtained from `FormalDP.mcdiarmid` with coordinate amplitude `γ`
  (`mcdiarmid_histogramFluctuation` is the `exp`-form intermediate).

The coordinate amplitude is exactly `γ` because replacing one record moves one
unit of mass between two cells, so two cell counts change by `±1` and
`½ ∑_c |ΔN_c| ≤ 1`.

Nothing is claimed here about the bias `eq:ambient-histogram-bias`, about the
profile kernel, or about any privacy statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

/-! ## The fluctuation functional -/

/-- The sampling fluctuation of the finite histogram, `F_{n,m}` of
`eq:ambient-histogram-mgf`: the scaled `L¹` deviation of the cell counts from
their center means `n p_c`. -/
def histogramFluctuation (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (γ : ℝ) (S : Dataset X n) : ℝ :=
  (γ / 2) * ∑ c : Option (Fin d),
    |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c|

omit [MeasurableSpace X] in
/-- The cell count never exceeds the sample size. -/
private lemma histogramCellCount_le (f : X → Option (Fin d)) (S : Dataset X n)
    (c : Option (Fin d)) : histogramCellCount f S c ≤ n := by
  calc histogramCellCount f S c
      = (Finset.univ.filter fun i : Fin n => f (S i) = c).card := rfl
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

omit [MeasurableSpace X] in
/-- The centered cell count is bounded by the count itself plus `n |p c|`. -/
private lemma abs_cellCountDev_le (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (c : Option (Fin d)) (S : Dataset X n) :
    |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| ≤
      (histogramCellCount f S c : ℝ) + (n : ℝ) * |p c| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : (0 : ℝ) ≤ (histogramCellCount f S c : ℝ) := Nat.cast_nonneg _
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · nlinarith [neg_le_abs (p c), hn]
  · nlinarith [le_abs_self (p c), hn, hN]

omit [MeasurableSpace X] in
/-- The centered cell count is bounded by `n + n |p c|`. -/
private lemma abs_cellCountDev_le_n (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (c : Option (Fin d)) (S : Dataset X n) :
    |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| ≤ (n : ℝ) + (n : ℝ) * |p c| :=
  (abs_cellCountDev_le f p c S).trans (by
    have hNn : (histogramCellCount f S c : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast histogramCellCount_le f S c
    linarith)

/-- The total absolute cell deviation is bounded by `n + n ∑ |p c|`. -/
private lemma sum_abs_cellCountDev_le (f : X → Option (Fin d))
    (p : Option (Fin d) → ℝ) (S : Dataset X n) :
    ∑ c : Option (Fin d), |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| ≤
      (n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c| := by
  calc ∑ c : Option (Fin d), |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c|
      ≤ ∑ c : Option (Fin d), ((histogramCellCount f S c : ℝ) + (n : ℝ) * |p c|) :=
        Finset.sum_le_sum fun c _ => abs_cellCountDev_le f p c S
    _ = ∑ c : Option (Fin d), (histogramCellCount f S c : ℝ) +
        (n : ℝ) * ∑ c : Option (Fin d), |p c| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c| := by
        rw [show ∑ c : Option (Fin d), (histogramCellCount f S c : ℝ) = (n : ℝ) from by
          rw [← Nat.cast_sum, sum_histogramCellCount]]

/-- The fluctuation is measurable in the dataset: each cell count is, and the
sum is finite. -/
theorem measurable_histogramFluctuation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (γ : ℝ) :
    Measurable (histogramFluctuation (n := n) f p γ) := by
  unfold histogramFluctuation
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun c _ => ?_
  exact ((measurable_histogramCellCount_coe f hf c).sub_const _).abs

/-- A crude a priori bound on the fluctuation, with no hypothesis on `p`. -/
theorem abs_histogramFluctuation_le (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (γ : ℝ) (S : Dataset X n) :
    |histogramFluctuation f p γ S| ≤
      |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|) := by
  have hnonneg : (0 : ℝ) ≤ ∑ c : Option (Fin d),
      |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  calc |histogramFluctuation f p γ S|
      = |γ / 2| * ∑ c : Option (Fin d),
          |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| := by
        rw [histogramFluctuation, abs_mul, abs_of_nonneg hnonneg]
    _ = |γ| / 2 * ∑ c : Option (Fin d),
          |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
    _ ≤ |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|) :=
        mul_le_mul_of_nonneg_left (sum_abs_cellCountDev_le f p S) (by positivity)

/-- The fluctuation is integrable under the iid sample law. -/
theorem integrable_histogramFluctuation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (γ : ℝ) {P : Measure X} [IsProbabilityMeasure P] :
    Integrable (histogramFluctuation f p γ) (iidLaw P n) := by
  have hmeas : Measurable (histogramFluctuation (n := n) f p γ) :=
    measurable_histogramFluctuation f hf p γ
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (|γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|)) ?_
  filter_upwards with S
  rw [Real.norm_eq_abs]
  exact abs_histogramFluctuation_le f p γ S

/-! ## Coordinate amplitude

Replacing one record moves one unit of mass, so two cell counts change by `±1`;
hence the fluctuation changes by at most `γ`. -/

/-- A single record replacement changes the fluctuation by at most `γ`. -/
theorem abs_histogramFluctuation_sub_le_of_adjacent (f : X → Option (Fin d))
    (p : Option (Fin d) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n}
    (h : Adjacent S T) :
    |histogramFluctuation f p γ S - histogramFluctuation f p γ T| ≤ γ := by
  have hsub : histogramFluctuation f p γ S - histogramFluctuation f p γ T =
      γ / 2 * ∑ c : Option (Fin d),
        (|(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| -
         |(histogramCellCount f T c : ℝ) - (n : ℝ) * p c|) := by
    rw [histogramFluctuation, histogramFluctuation, ← mul_sub, ← Finset.sum_sub_distrib]
  have hbound : |∑ c : Option (Fin d),
        (|(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| -
         |(histogramCellCount f T c : ℝ) - (n : ℝ) * p c|)| ≤ 2 := by
    calc |∑ c : Option (Fin d),
          (|(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| -
           |(histogramCellCount f T c : ℝ) - (n : ℝ) * p c|)|
        ≤ ∑ c : Option (Fin d),
          |(|(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| -
            |(histogramCellCount f T c : ℝ) - (n : ℝ) * p c|)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Option (Fin d),
          |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)| := by
          refine Finset.sum_le_sum fun c _ => (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
          congr 1
          ring
      _ ≤ 2 := sum_abs_histogramCellCount_sub_le_of_adjacent f h
  rw [hsub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ γ / 2 by linarith)]
  have := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ γ / 2 by linarith)
  linarith

/-- Coordinate-update form of the amplitude bound, matching the hypothesis of
`FormalDP.mcdiarmid`. -/
theorem abs_histogramFluctuation_update_sub_le (f : X → Option (Fin d))
    (p : Option (Fin d) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin n) (ω : Dataset X n)
    (y z : X) :
    |histogramFluctuation f p γ (Function.update ω i y) -
        histogramFluctuation f p γ (Function.update ω i z)| ≤ γ := by
  by_cases hyz : y = z
  · subst hyz
    simpa using hγ
  · refine abs_histogramFluctuation_sub_le_of_adjacent f p hγ ?_
    exact ⟨i, by simpa only [Function.update_self] using hyz,
      fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj]⟩

/-! ## The sub-Gaussian bound -/

/-- **`eq:ambient-histogram-mgf`, exponential form.**  The moment generating
function of the centred fluctuation is at most `exp (t² n γ²/8)` for `t ≥ 0`.
This is `FormalDP.mcdiarmid` at coordinate amplitude `γ`. -/
theorem mcdiarmid_histogramFluctuation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {P : Measure X}
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (t * (histogramFluctuation f p γ S -
        ∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) ∂(iidLaw P n)
      ≤ Real.exp (t ^ 2 * (n : ℝ) * γ ^ 2 / 8) := by
  have h := FormalDP.mcdiarmid P (histogramFluctuation f p γ)
    (measurable_histogramFluctuation f hf p γ) (fun _ : Fin n => γ) (fun _ => hγ)
    (fun i ω y z => abs_histogramFluctuation_update_sub_le f p hγ i ω y z) ht
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **`eq:ambient-histogram-mgf`, logarithmic form.**  The second display of the
equation: `log E e^{t(F_{n,m} - E F_{n,m})} ≤ t² n γ²/8` for `t ≥ 0`. -/
theorem cgf_histogramFluctuation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {P : Measure X}
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    cgf (fun S : Dataset X n => histogramFluctuation f p γ S -
        ∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n)) (iidLaw P n) t
      ≤ t ^ 2 * (n : ℝ) * γ ^ 2 / 8 := by
  set F : Dataset X n → ℝ := histogramFluctuation f p γ with hF
  set m : ℝ := ∫ S', F S' ∂(iidLaw P n) with hm
  set B : ℝ := |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|) with hB
  have hmain : ∫ S, Real.exp (t * (F S - m)) ∂(iidLaw P n) ≤
      Real.exp (t ^ 2 * (n : ℝ) * γ ^ 2 / 8) := by
    have h := mcdiarmid_histogramFluctuation (n := n) f hf p hγ (P := P) ht
    simpa only [hF, hm] using h
  have hmeas : Measurable F := by
    rw [hF]; exact measurable_histogramFluctuation f hf p γ
  have hbnd : ∀ S : Dataset X n, F S - m ≤ B + |m| := by
    intro S
    have h1 : F S ≤ B := (le_abs_self (F S)).trans (by
      rw [hF, hB]
      exact abs_histogramFluctuation_le f p γ S)
    linarith [neg_le_abs m]
  have hInt : Integrable (fun S => Real.exp (t * (F S - m))) (iidLaw P n) := by
    refine Integrable.of_bound ?_ (Real.exp (t * (B + |m|))) ?_
    · exact (((hmeas.sub_const m).const_mul t).exp).aestronglyMeasurable
    · filter_upwards with S
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hbnd S) ht
  have hpos : 0 < mgf (fun S : Dataset X n => F S - m) (iidLaw P n) t := mgf_pos hInt
  rw [cgf]
  refine (Real.log_le_iff_le_exp hpos).mpr ?_
  simpa only [mgf] using hmain

/-! ## Moments of the cell counts

The first display of `eq:ambient-histogram-mgf` needs the exact second moment of
a cell count under `iidLaw P n`.  The cell count is a sum of `n` iid Bernoulli
indicators `1_{f · = c}` with success probability `p c`, so its variance is
`n p_c (1 - p_c)`. -/

/-- The per-record cell indicator is measurable. -/
private lemma measurable_cellIf (f : X → Option (Fin d)) (hf : Measurable f)
    (c : Option (Fin d)) :
    Measurable fun x : X => (if f x = c then (1 : ℝ) else 0) :=
  Measurable.ite (hf (measurableSet_singleton c)) measurable_const measurable_const

/-- A cell indicator is integrable under any probability measure. -/
private lemma integrable_cellIf (f : X → Option (Fin d)) (hf : Measurable f)
    (c : Option (Fin d)) {P : Measure X} [IsProbabilityMeasure P] :
    Integrable (fun x : X => (if f x = c then (1 : ℝ) else 0)) P := by
  refine Integrable.of_bound (measurable_cellIf f hf c).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- The integral of a cell indicator is the cell probability. -/
private lemma integral_cellIf (f : X → Option (Fin d)) (hf : Measurable f)
    (c : Option (Fin d)) {P : Measure X} [IsProbabilityMeasure P] :
    ∫ x, (if f x = c then (1 : ℝ) else 0) ∂P = (P (f ⁻¹' {c})).toReal := by
  have hle := integral_comp_finite_fibers (P := P) f hf
    (fun c' : Option (Fin d) => if c' = c then (1 : ℝ) else 0)
  have hsum : ∑ c' : Option (Fin d),
      (if c' = c then (1 : ℝ) else 0) * (P (f ⁻¹' {c'})).toReal =
        (P (f ⁻¹' {c})).toReal := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; rw [ite_eq_right hb, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rwa [hsum] at hle

/-- The integral of one record's cell indicator is the cell probability. -/
private lemma integral_cellIf_eval (f : X → Option (Fin d)) (hf : Measurable f)
    (c : Option (Fin d)) (i : Fin n) {P : Measure X} [IsProbabilityMeasure P] :
    ∫ S : Dataset X n, (if f (S i) = c then (1 : ℝ) else 0) ∂(iidLaw P n) =
      (P (f ⁻¹' {c})).toReal := by
  have hmap := integral_map (μ := iidLaw P n) (φ := fun S : Dataset X n => S i)
    (f := fun x : X => (if f x = c then (1 : ℝ) else 0))
    (measurable_pi_apply i).aemeasurable (measurable_cellIf f hf c).aestronglyMeasurable
  rw [iidLaw_coordinate P i] at hmap
  rw [hmap.symm, integral_cellIf f hf c]

/-- The mean cell count is `n p`. -/
private lemma integral_histogramCellCount (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    ∫ S, (histogramCellCount f S c : ℝ) ∂(iidLaw P n) = (n : ℝ) * p c := by
  have hint : ∀ i : Fin n, Integrable
      (fun S : Dataset X n => (if f (S i) = c then (1 : ℝ) else 0)) (iidLaw P n) := by
    intro i
    refine Integrable.of_bound
      ((measurable_cellIf f hf c).comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
    filter_upwards with S
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hstep : ∀ i : Fin n,
      ∫ S : Dataset X n, (if f (S i) = c then (1 : ℝ) else 0) ∂(iidLaw P n) = p c :=
    fun i => (integral_cellIf_eval f hf c i).trans (hp c).symm
  simp_rw [histogramCellCount_coe_eq_sum]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
  simp_rw [hstep]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The centered cell indicator has mean zero. -/
private lemma integral_cellIf_sub (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    ∫ x, ((if f x = c then (1 : ℝ) else 0) - p c) ∂P = 0 := by
  rw [integral_sub (integrable_cellIf f hf c (P := P)) (integrable_const (p c)),
    integral_cellIf f hf c, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul, ← hp c]
  ring

/-- The second moment of the centered cell indicator is `p (1 - p)`. -/
private lemma integral_cellIf_sub_sq (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    ∫ x, ((if f x = c then (1 : ℝ) else 0) - p c) ^ 2 ∂P = p c - (p c) ^ 2 := by
  have hpt : ∀ x : X, ((if f x = c then (1 : ℝ) else 0) - p c) ^ 2 =
      (1 - 2 * p c) * (if f x = c then (1 : ℝ) else 0) + (p c) ^ 2 := by
    intro x
    by_cases h : f x = c
    · simp only [ite_eq_left h]; ring
    · simp only [ite_eq_right h]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add ((integrable_cellIf f hf c (P := P)).const_mul _) (integrable_const _),
    integral_const_mul, integral_cellIf f hf c, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, ← hp c]
  ring

/-- The centered cell indicator has second moment `p (1 - p)`. -/
private lemma variance_cellIf_sub (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    variance (fun x : X => (if f x = c then (1 : ℝ) else 0) - p c) P =
      p c - (p c) ^ 2 := by
  rw [variance_of_integral_eq_zero
    ((measurable_cellIf f hf c).sub_const _).aemeasurable (integral_cellIf_sub f hf hp c),
    integral_cellIf_sub_sq f hf hp c]

/-- **Variance of the centered cell count.**  The cell count is a sum of `n` iid
Bernoulli indicators, so `Var[N_c - n p_c] = n p_c (1 - p_c)`. -/
private lemma variance_cellCountDev (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    variance (fun S : Dataset X n => (histogramCellCount f S c : ℝ) - (n : ℝ) * p c)
      (iidLaw P n) = (n : ℝ) * (p c - (p c) ^ 2) := by
  have hmemLp : MemLp (fun x : X => (if f x = c then (1 : ℝ) else 0) - p c) 2 P := by
    refine MemLp.of_bound ((measurable_cellIf f hf c).sub_const _).aestronglyMeasurable
      (1 + |p c|) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases h : f x = c
    · rw [ite_eq_left h, abs_sub_le_iff]
      constructor <;> nlinarith [le_abs_self (p c), neg_le_abs (p c)]
    · rw [ite_eq_right h, show (0 : ℝ) - p c = -(p c) from by ring, abs_neg]
      linarith [abs_nonneg (p c)]
  have hfe : (fun S : Dataset X n => ∑ i : Fin n,
        ((if f (S i) = c then (1 : ℝ) else 0) - p c)) =
      (∑ i : Fin n, fun ω : Dataset X n =>
        ((if f (ω i) = c then (1 : ℝ) else 0) - p c)) := by
    funext S
    rw [Finset.sum_apply]
  have hZ : (fun S : Dataset X n => (histogramCellCount f S c : ℝ) - (n : ℝ) * p c) =
      fun S => ∑ i : Fin n, ((if f (S i) = c then (1 : ℝ) else 0) - p c) := by
    funext S
    rw [histogramCellCount_coe_eq_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => P)
    (X := fun _ : Fin n => fun x : X => (if f x = c then (1 : ℝ) else 0) - p c)
    (fun _ => hmemLp)
  rw [show (iidLaw P n) = Measure.pi (fun _ : Fin n => P) from rfl, hZ, hfe, h]
  simp_rw [variance_cellIf_sub f hf hp c]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Second moment of the centered cell count.** -/
private lemma integral_cellCountDev_sq (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] {p : Option (Fin d) → ℝ}
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (c : Option (Fin d)) :
    ∫ S, ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 ∂(iidLaw P n) =
      (n : ℝ) * (p c - (p c) ^ 2) := by
  have hmeas : AEMeasurable
      (fun S : Dataset X n => (histogramCellCount f S c : ℝ) - (n : ℝ) * p c)
      (iidLaw P n) := ((measurable_histogramCellCount_coe f hf c).sub_const _).aemeasurable
  have hintc : Integrable (fun S : Dataset X n => (histogramCellCount f S c : ℝ))
      (iidLaw P n) := by
    refine Integrable.of_bound (measurable_histogramCellCount_coe f hf c).aestronglyMeasurable
      (n : ℝ) ?_
    filter_upwards with S
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast histogramCellCount_le f S c
  have hmean : ∫ S, ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ∂(iidLaw P n) = 0 := by
    rw [integral_sub hintc (integrable_const _), integral_histogramCellCount f hf hp c,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [← variance_of_integral_eq_zero hmeas hmean, variance_cellCountDev f hf hp c]

/-! ## The mean bound -/

/-- `L¹ ≤ L²` on a probability space: since `Var g = ∫ g² - (∫ g)²` is nonnegative,
`(∫ g)² ≤ ∫ g²` and hence `∫ g ≤ √(∫ g²)`. -/
private theorem integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ∫ ω, g ω ∂μ ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hv : (0 : ℝ) ≤ ∫ ω, g ω ^ 2 ∂μ - (∫ ω, g ω ∂μ) ^ 2 := by
    have h := variance_nonneg g μ
    rw [variance_eq_sub hg] at h
    simpa only [Pi.pow_apply] using h
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **`eq:ambient-histogram-mgf`, mean bound.**  The first display of the
equation: `E F_{n,m} ≤ (γ/2) √(d_m n)`, where `d_m` is the number of cells
`Fintype.card (Option (Fin d))`.

The proof is Cauchy–Schwarz in the cells together with the exact Bernoulli
variance `n p_c (1 - p_c)` of a cell count:
`E ∑_c |N_c - n p_c| ≤ √(d_m) √(E ∑_c (N_c - n p_c)²) = √(d_m n (1 - ∑_c p_c²))`. -/
theorem integral_histogramFluctuation_le (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ S, histogramFluctuation f p γ S ∂(iidLaw P n) ≤
      γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * n) := by
  have hcard : (0 : ℝ) ≤ (Fintype.card (Option (Fin d)) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hγ2 : (0 : ℝ) ≤ γ / 2 := by linarith
  have hp_sum : ∑ c : Option (Fin d), p c = 1 :=
    (Finset.sum_congr rfl fun c _ => hp c).trans (sum_cellProb_eq_one f hf)
  set W : Dataset X n → ℝ := fun S => ∑ c : Option (Fin d),
    |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| with hW
  set B : ℝ := (n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c| with hB
  have hWmeas : Measurable W := by
    rw [hW]
    exact Finset.measurable_sum _ fun c _ =>
      ((measurable_histogramCellCount_coe f hf c).sub_const _).abs
  have hWbound_pt : ∀ S : Dataset X n, ‖W S‖ ≤ B := by
    intro S
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by rw [hW]; exact Finset.sum_nonneg fun c _ => abs_nonneg _), hW, hB]
    exact sum_abs_cellCountDev_le f p S
  have hWbound : ∀ᵐ S ∂(iidLaw P n), ‖W S‖ ≤ B :=
    Filter.Eventually.of_forall hWbound_pt
  have hW2bound : ∀ᵐ S ∂(iidLaw P n), ‖W S ^ 2‖ ≤ B ^ 2 := by
    filter_upwards with S
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc W S ^ 2 = |W S| ^ 2 := (sq_abs (W S)).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hWbound_pt S) 2
  have hIntW2 : Integrable (fun S : Dataset X n => W S ^ 2) (iidLaw P n) :=
    Integrable.of_bound (hWmeas.pow_const 2).aestronglyMeasurable (B ^ 2) hW2bound
  have hsqrt : ∫ S, W S ∂(iidLaw P n) ≤
      Real.sqrt (∫ S, W S ^ 2 ∂(iidLaw P n)) :=
    integral_le_sqrt_integral_sq (MemLp.of_bound hWmeas.aestronglyMeasurable B hWbound)
  -- Second moment of `W`
  have hpt : ∀ S : Dataset X n, W S ^ 2 ≤
      (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
        ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 := by
    intro S
    rw [hW]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun c : Option (Fin d) => |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c|)
    rw [Finset.card_univ] at hcs
    refine hcs.trans (le_of_eq ?_)
    simp only [sq_abs]
  have hmeasP : Measurable fun S : Dataset X n =>
      (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
        ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 :=
    measurable_const.fun_mul (Finset.measurable_sum _ fun c _ =>
      ((measurable_histogramCellCount_coe f hf c).sub_const _).pow_const 2)
  have hIntP : Integrable (fun S : Dataset X n =>
      (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
        ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2) (iidLaw P n) := by
    refine Integrable.of_bound hmeasP.aestronglyMeasurable
      ((Fintype.card (Option (Fin d)) : ℝ) *
        ∑ c : Option (Fin d), ((n : ℝ) + (n : ℝ) * |p c|) ^ 2) ?_
    filter_upwards with S
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hcard (Finset.sum_nonneg fun c _ => sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hcard
    calc ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2
        = |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| ^ 2 := (sq_abs _).symm
      _ ≤ ((n : ℝ) + (n : ℝ) * |p c|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_cellCountDev_le_n f p c S) 2
  have hW2 : ∫ S, W S ^ 2 ∂(iidLaw P n) ≤
      (Fintype.card (Option (Fin d)) : ℝ) * n := by
    have hsum_sq : ∑ c : Option (Fin d), (p c - (p c) ^ 2) ≤ 1 := by
      rw [Finset.sum_sub_distrib, hp_sum]
      have : (0 : ℝ) ≤ ∑ c : Option (Fin d), (p c) ^ 2 :=
        Finset.sum_nonneg fun c _ => sq_nonneg _
      linarith
    have hIntZ : ∀ c : Option (Fin d), Integrable
        (fun S : Dataset X n => ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2)
        (iidLaw P n) := by
      intro c
      refine Integrable.of_bound
        (((measurable_histogramCellCount_coe f hf c).sub_const _).pow_const 2).aestronglyMeasurable
        (((n : ℝ) + (n : ℝ) * |p c|) ^ 2) ?_
      filter_upwards with S
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2
          = |(histogramCellCount f S c : ℝ) - (n : ℝ) * p c| ^ 2 := (sq_abs _).symm
        _ ≤ ((n : ℝ) + (n : ℝ) * |p c|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_cellCountDev_le_n f p c S) 2
    calc ∫ S, W S ^ 2 ∂(iidLaw P n)
        ≤ ∫ S, (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
            ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 ∂(iidLaw P n) :=
          integral_mono hIntW2 hIntP hpt
      _ = (Fintype.card (Option (Fin d)) : ℝ) * ∫ S, ∑ c : Option (Fin d),
            ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 ∂(iidLaw P n) :=
          integral_const_mul _ _
      _ = (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
            ∫ S, ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) ^ 2 ∂(iidLaw P n) := by
          rw [MeasureTheory.integral_finsetSum Finset.univ (fun c _ => hIntZ c)]
      _ = (Fintype.card (Option (Fin d)) : ℝ) * ∑ c : Option (Fin d),
            (n : ℝ) * (p c - (p c) ^ 2) := by
          congr 1
          exact Finset.sum_congr rfl fun c _ => integral_cellCountDev_sq f hf hp c
      _ = (Fintype.card (Option (Fin d)) : ℝ) *
            ((n : ℝ) * ∑ c : Option (Fin d), (p c - (p c) ^ 2)) := by
          simp only [Finset.mul_sum]
      _ ≤ (Fintype.card (Option (Fin d)) : ℝ) * n := by
          refine mul_le_mul_of_nonneg_left ?_ hcard
          nlinarith [hsum_sq, hn]
  have hFsplit : ∫ S, histogramFluctuation f p γ S ∂(iidLaw P n) =
      γ / 2 * ∫ S, W S ∂(iidLaw P n) := by
    have hfun : (fun S : Dataset X n => histogramFluctuation f p γ S) =
        fun S => γ / 2 * W S := by
      funext S
      rw [hW]
      rfl
    rw [hfun, integral_const_mul]
  rw [hFsplit]
  calc γ / 2 * ∫ S, W S ∂(iidLaw P n)
      ≤ γ / 2 * Real.sqrt (∫ S, W S ^ 2 ∂(iidLaw P n)) :=
        mul_le_mul_of_nonneg_left hsqrt hγ2
    _ ≤ γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * n) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW2) hγ2

end FormalDP
