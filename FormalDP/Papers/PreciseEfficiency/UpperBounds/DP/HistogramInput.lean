import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteHistogramRelease
import FormalDP.Statistics.DensityModels.TangentL1Measurable
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramPartitionConstruction

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramInput

The concrete finite histogram input of `eq:finite-histogram-input` and the
sensitivity bound used by `prop:finite-histogram-profile-release`.

For a measurable finite partition `f : X → Option (Fin d)` and the actual cell
probabilities `p c = P₀(f ⁻¹' {c})` of the center law, the input is

  `H_n(S) = γ_n ∑_c (N_c(S) - n p_c) / p_c · 1_{f ⁻¹' {c}}`,

where `N_c(S)` counts the records of `S` in cell `c`.  This file proves that the
map is measurable in the record, that its integral is the scaled centered count,
and — the step the privacy proposition actually uses — that a single record
replacement changes the input by at most `γ_n` in the manuscript's half-`L¹`
norm, because it moves one unit between two cells:

  `½ ∫ |H_n(S) - H_n(T)| dP₀ = γ_n · ½ ∑_c |N_c(S) - N_c(T)| ≤ γ_n`.

The manuscript's `E₀` norm is the half-`L¹` norm `½ ∫ |·| dP₀`, so the displayed
half-integral is exactly `‖H_n(S) - H_n(T)‖_{E₀}`; the plain `L¹` value is twice
it.  The constant is therefore exactly the manuscript's `γ_n`, and the halving
is not absorbed into the calibration.

The input is centered under P₀ for every dataset, packaged in `TangentL1 P₀`,
and measurable as a function of the dataset. `isApproxDP_histogramInput`
gives exact calibrated privacy for any center probability law and positive-mass
partition. No density regularity is needed for this finite-sample declaration.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

/-- The cell indicators of one fixed label sum to one. -/
theorem sum_cellIndicator (a : Option (Fin d)) :
    ∑ c : Option (Fin d), (if a = c then (1 : ℝ) else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    rw [ite_eq_right (Ne.symm hc)]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The same indicators have total absolute mass one. -/
theorem sum_abs_cellIndicator (a : Option (Fin d)) :
    ∑ c : Option (Fin d), |if a = c then (1 : ℝ) else 0| = 1 := by
  rw [← sum_cellIndicator a]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : a = c <;> simp [h]

/-! ## Cell counts -/

/-- Number of records of `S` that fall in the cell labeled `c`. -/
def histogramCellCount (f : X → Option (Fin d)) (S : Dataset X n)
    (c : Option (Fin d)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f (S i) = c).card

/-- The cell count is the sum of the per-record cell indicators. -/
theorem histogramCellCount_coe_eq_sum (f : X → Option (Fin d)) (S : Dataset X n)
    (c : Option (Fin d)) :
    (histogramCellCount f S c : ℝ) =
      ∑ i : Fin n, if f (S i) = c then (1 : ℝ) else 0 := by
  classical
  rw [histogramCellCount, Finset.card_filter]
  push_cast
  rfl

/-- The cell counts sum to the sample size. -/
theorem sum_histogramCellCount (f : X → Option (Fin d)) (S : Dataset X n) :
    ∑ c : Option (Fin d), histogramCellCount f S c = n := by
  classical
  have h : (∑ c : Option (Fin d), histogramCellCount f S c : ℝ) = (n : ℝ) := by
    push_cast
    simp only [histogramCellCount_coe_eq_sum]
    rw [Finset.sum_comm]
    simp
  exact_mod_cast h

/-- When two datasets differ only at the index `i`, a cell count difference is
carried entirely by that index. -/
theorem histogramCellCount_sub_eq (f : X → Option (Fin d)) {S T : Dataset X n}
    {i : Fin n} (h : ∀ j, j ≠ i → S j = T j) (c : Option (Fin d)) :
    (histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ) =
      (if f (S i) = c then (1 : ℝ) else 0) -
        (if f (T i) = c then (1 : ℝ) else 0) := by
  classical
  rw [histogramCellCount_coe_eq_sum, histogramCellCount_coe_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hj
    rw [h j hj, sub_self]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- A single record replacement changes the cell counts in `L¹` by at most two:
one unit leaves a cell and one unit enters a cell. -/
theorem sum_abs_histogramCellCount_sub_le_of_adjacent
    (f : X → Option (Fin d)) {S T : Dataset X n} (h : Adjacent S T) :
    ∑ c : Option (Fin d),
      |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)| ≤ 2 := by
  classical
  obtain ⟨i, _, hrest⟩ := h
  have hterm : ∀ c : Option (Fin d),
      |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)| ≤
        |if f (S i) = c then (1 : ℝ) else 0| +
          |if f (T i) = c then (1 : ℝ) else 0| := by
    intro c
    rw [histogramCellCount_sub_eq f hrest c, abs_sub_le_iff]
    constructor
    · have h₁ := le_abs_self (if f (S i) = c then (1 : ℝ) else 0)
      have h₂ := neg_le_abs (if f (T i) = c then (1 : ℝ) else 0)
      linarith
    · have h₁ := neg_le_abs (if f (S i) = c then (1 : ℝ) else 0)
      have h₂ := le_abs_self (if f (T i) = c then (1 : ℝ) else 0)
      linarith
  calc ∑ c : Option (Fin d),
        |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)|
      ≤ ∑ c : Option (Fin d),
          (|if f (S i) = c then (1 : ℝ) else 0| +
            |if f (T i) = c then (1 : ℝ) else 0|) :=
        Finset.sum_le_sum fun c _ => hterm c
    _ = (∑ c : Option (Fin d), |if f (S i) = c then (1 : ℝ) else 0|) +
        (∑ c : Option (Fin d), |if f (T i) = c then (1 : ℝ) else 0|) :=
        Finset.sum_add_distrib
    _ = 1 + 1 := by
        congr 1
        · exact sum_abs_cellIndicator (f (S i))
        · exact sum_abs_cellIndicator (f (T i))
    _ = 2 := by norm_num

/-! ## The histogram input -/

/-- The cell profile of the histogram input: the centered cell count divided by
the cell probability, before scaling by `γ`. -/
def histogramCellProfile (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (S : Dataset X n) (c : Option (Fin d)) : ℝ :=
  (p c)⁻¹ * ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c)

/-- The finite histogram input of `eq:finite-histogram-input`. -/
def histogramInput (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ) (γ : ℝ)
    (S : Dataset X n) : X → ℝ :=
  fun x => γ * histogramCellProfile f p S (f x)

/-- The input is measurable as a function of the record. -/
theorem histogramInput_measurable (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (γ : ℝ) (S : Dataset X n) :
    Measurable (histogramInput f p γ S) := by
  have hg : Measurable fun c : Option (Fin d) => histogramCellProfile f p S c :=
    measurable_of_finite _
  exact (hg.comp hf).const_mul γ

/-- Multiplying the cell profile by the cell probability recovers the centered
count difference. -/
theorem histogramCellProfile_mul (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (S : Dataset X n) {c : Option (Fin d)} (hc : p c ≠ 0) :
    histogramCellProfile f p S c * p c =
      (histogramCellCount f S c : ℝ) - (n : ℝ) * p c := by
  unfold histogramCellProfile
  rw [mul_assoc, mul_comm ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) (p c),
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The difference of two cell profiles is the difference of the centered counts
scaled by the inverse cell probability. -/
theorem histogramCellProfile_sub (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    (S T : Dataset X n) (c : Option (Fin d)) :
    histogramCellProfile f p S c - histogramCellProfile f p T c =
      (p c)⁻¹ * ((histogramCellCount f S c : ℝ) -
        (histogramCellCount f T c : ℝ)) := by
  unfold histogramCellProfile
  ring

/-- With a positive cell probability, the absolute cell-profile difference times
that probability is the absolute count difference. -/
theorem abs_histogramCellProfile_sub_mul (f : X → Option (Fin d))
    (p : Option (Fin d) → ℝ) (S T : Dataset X n) {c : Option (Fin d)}
    (hc : 0 < p c) :
    |histogramCellProfile f p S c - histogramCellProfile f p T c| * p c =
      |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)| := by
  have hne : p c ≠ 0 := hc.ne'
  rw [histogramCellProfile_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  rw [mul_comm ((p c)⁻¹ * |_|) (p c), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The exact `L¹` change of the histogram input under a single record
replacement, in the manuscript's half-`L¹` norm. -/
theorem half_integral_abs_histogramInput_sub_of_adjacent
    (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (hp_pos : ∀ c, 0 < p c)
    {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n} (h : Adjacent S T) :
    (1 / 2) * (∫ x, |histogramInput f p γ S x - histogramInput f p γ T x| ∂P) ≤
      γ * ((1 / 2) * ∑ c : Option (Fin d),
        |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)|) := by
  classical
  have hfun : ∀ x, |histogramInput f p γ S x - histogramInput f p γ T x| =
      γ * |histogramCellProfile f p S (f x) - histogramCellProfile f p T (f x)| := by
    intro x
    rw [histogramInput, histogramInput, ← mul_sub, abs_mul, abs_of_nonneg hγ]
  have hint : (∫ x, |histogramInput f p γ S x - histogramInput f p γ T x| ∂P) =
      γ * ∑ c : Option (Fin d),
        |histogramCellProfile f p S c - histogramCellProfile f p T c| *
          (P (f ⁻¹' {c})).toReal := by
    simp_rw [hfun]
    rw [integral_const_mul]
    rw [integral_comp_finite_fibers f hf
      (fun c => |histogramCellProfile f p S c - histogramCellProfile f p T c|)]
  have hcell : ∀ c : Option (Fin d),
      |histogramCellProfile f p S c - histogramCellProfile f p T c| *
          (P (f ⁻¹' {c})).toReal =
        |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)| := by
    intro c
    rw [← hp c]
    exact abs_histogramCellProfile_sub_mul f p S T (hp_pos c)
  rw [hint, Finset.sum_congr rfl fun c _ => hcell c]
  exact le_of_eq (by ring)

/-- The manuscript's sensitivity bound: one record replacement moves the finite
histogram input by at most `γ` in the half-`L¹` norm `‖·‖_{E₀} = ½ ∫ |·| dP₀`.
This is the only input the privacy proposition `prop:finite-histogram-profile-release`
needs, and it does not depend on the choice of partition. -/
theorem half_integral_abs_histogramInput_sub_le_of_adjacent
    (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (hp_pos : ∀ c, 0 < p c)
    {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n} (h : Adjacent S T) :
    (1 / 2) * (∫ x, |histogramInput f p γ S x - histogramInput f p γ T x| ∂P) ≤ γ := by
  refine (half_integral_abs_histogramInput_sub_of_adjacent f hf p hp_pos hp hγ h).trans ?_
  have hsum := sum_abs_histogramCellCount_sub_le_of_adjacent f h
  have hhalf : (1 / 2) * (∑ c : Option (Fin d),
      |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)|) ≤ 1 := by
    linarith
  calc γ * ((1 / 2) * ∑ c : Option (Fin d),
        |(histogramCellCount f S c : ℝ) - (histogramCellCount f T c : ℝ)|)
      ≤ γ * 1 := mul_le_mul_of_nonneg_left hhalf hγ
    _ = γ := mul_one γ

/-- The same bound with the cell probabilities read off the center law of an
`L¹`-C¹ density-score model, using the strictly positive partition produced by
the partition construction. -/
theorem half_integral_abs_histogramInput_sub_le_of_center
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n} (h : Adjacent S T) :
    (1 / 2) * (∫ x,
        |histogramInput f (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal) γ S x -
          histogramInput f (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal) γ T x| ∂
        M.centerLaw θ₀) ≤ γ := by
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  refine half_integral_abs_histogramInput_sub_le_of_adjacent f hf _ ?_ (fun c => rfl)
    hγ h
  intro c
  exact ENNReal.toReal_pos (hpos c) (measure_ne_top _ _)


/-! ## Centering and the `E₀` coordinate -/

/-- The cell probabilities of a measurable finite partition of a probability
space sum to one. -/
theorem sum_cellProb_eq_one {P : Measure X} [IsProbabilityMeasure P]
    (f : X → Option (Fin d)) (hf : Measurable f) :
    ∑ c : Option (Fin d), (P (f ⁻¹' {c})).toReal = 1 := by
  have h := integral_comp_finite_fibers (P := P) f hf (fun _ : Option (Fin d) => (1 : ℝ))
  simpa using h.symm

/-- The mean of the finite histogram input is the scaled centered count. -/
theorem integral_histogramInput (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (hp0 : ∀ c, p c ≠ 0)
    (γ : ℝ) (S : Dataset X n) :
    (∫ x, histogramInput f p γ S x ∂P) =
      γ * ∑ c : Option (Fin d),
        ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) := by
  have hcomp := integral_comp_finite_fibers (P := P) f hf (histogramCellProfile f p S)
  have h1 : (∫ x, histogramInput f p γ S x ∂P) =
      γ * ∑ c : Option (Fin d),
        histogramCellProfile f p S c * (P (f ⁻¹' {c})).toReal := by
    simp only [histogramInput]
    rw [integral_const_mul]
    exact congrArg (fun z => γ * z) hcomp
  have hterm : ∀ c : Option (Fin d),
      histogramCellProfile f p S c * (P (f ⁻¹' {c})).toReal =
        (histogramCellCount f S c : ℝ) - (n : ℝ) * p c := by
    intro c
    rw [← hp c]
    exact histogramCellProfile_mul f p S (hp0 c)
  have hsum : (∑ c : Option (Fin d),
        histogramCellProfile f p S c * (P (f ⁻¹' {c})).toReal) =
      ∑ c : Option (Fin d),
        ((histogramCellCount f S c : ℝ) - (n : ℝ) * p c) :=
    Finset.sum_congr rfl fun c _ => hterm c
  rw [h1, hsum]

/-- The histogram input is centered: it lies in the manuscript's `E₀`. -/
theorem integral_histogramInput_eq_zero (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (hp0 : ∀ c, p c ≠ 0)
    (γ : ℝ) (S : Dataset X n) :
    (∫ x, histogramInput f p γ S x ∂P) = 0 := by
  rw [integral_histogramInput f hf p hp hp0 γ S, Finset.sum_sub_distrib,
    ← Nat.cast_sum, sum_histogramCellCount, ← Finset.mul_sum]
  simp only [hp]
  rw [sum_cellProb_eq_one f hf]
  ring

/-- On a finite partition the histogram input is bounded, hence integrable. -/
theorem integrable_histogramInput (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (γ : ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (S : Dataset X n) :
    Integrable (histogramInput f p γ S) P := by
  have hmeas : Measurable (histogramInput f p γ S) := histogramInput_measurable f hf p γ S
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (|γ| * ∑ c : Option (Fin d), |histogramCellProfile f p S c|) ?_
  filter_upwards with x
  rw [histogramInput, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
  exact Finset.single_le_sum (fun c _ => abs_nonneg (histogramCellProfile f p S c))
    (Finset.mem_univ (f x))

/-- The finite histogram input as an element of the manuscript's `E₀`, using the
half-`L¹` tangent coordinate: the instance distance of the coordinate is exactly
the half-`L¹` distance of the underlying inputs. -/
def histogramTangentInput (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (hp0 : ∀ c, p c ≠ 0)
    (γ : ℝ) (S : Dataset X n) : TangentL1 P :=
  halfTangentCoordinate (histogramInput f p γ S)
    (integrable_histogramInput f hf p γ S)
    (integral_histogramInput_eq_zero f hf p hp hp0 γ S)

/-- The `E₀` distance of two histogram inputs under a single record replacement
is at most `γ`: this is the hypothesis consumed by the release proposition, with
the manuscript's constant and no extra factor. -/
theorem dist_histogramTangentInput_le_of_adjacent
    (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (hp_pos : ∀ c, 0 < p c)
    {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n} (h : Adjacent S T) :
    dist (histogramTangentInput f hf p hp (fun c => (hp_pos c).ne') γ S)
      (histogramTangentInput f hf p hp (fun c => (hp_pos c).ne') γ T) ≤ γ := by
  unfold histogramTangentInput
  rw [halfTangentCoordinate_dist]
  have hmain := half_integral_abs_histogramInput_sub_le_of_adjacent f hf p hp_pos hp hγ h
  simp only [Real.norm_eq_abs]
  rw [show (∫ x, |histogramInput f p γ S x - histogramInput f p γ T x| ∂P) / 2 =
      1 / 2 * (∫ x, |histogramInput f p γ S x - histogramInput f p γ T x| ∂P) by ring]
  exact hmain

/-- The same `E₀` distance bound for the partition and cell probabilities
selected from an `L¹`-C¹ density-score model. -/
theorem dist_histogramTangentInput_le_of_center
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) {S T : Dataset X n} (h : Adjacent S T) :
    dist (histogramTangentInput f hf (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal)
        (fun c => rfl) (fun c => ENNReal.toReal_ne_zero.mpr
          ⟨hpos c, measure_ne_top _ _⟩) γ S)
      (histogramTangentInput f hf (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal)
        (fun c => rfl) (fun c => ENNReal.toReal_ne_zero.mpr
          ⟨hpos c, measure_ne_top _ _⟩) γ T) ≤ γ := by
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  exact dist_histogramTangentInput_le_of_adjacent f hf _ (fun c =>
    ENNReal.toReal_pos (hpos c) (measure_ne_top _ _)) (fun c => rfl) hγ h


/-- A bounded function of a finite-valued measurable statistic is integrable.
This is the first ingredient of the continuous linear map that turns a cell
profile into an element of `L¹(P)`, which is what makes the histogram input
measurable in the dataset. -/
theorem integrable_comp_finite (f : X → Option (Fin d)) (hf : Measurable f)
    (w : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P] :
    Integrable (fun x => w (f x)) P := by
  refine Integrable.of_bound ((measurable_of_finite w).comp hf).aestronglyMeasurable
    (∑ c : Option (Fin d), |w c|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun c _ => abs_nonneg (w c)) (Finset.mem_univ (f x))

/-! ## The cell profile as a continuous linear map into `L¹` -/

/-- A cell profile is sent to its `L¹(P)` element by a bounded linear map.  This
is what makes the histogram input measurable in the dataset: the input is the
image of the measurable cell-profile vector, and continuity supplies
measurability of the linear part. -/
noncomputable def cellProfileLpMap (f : X → Option (Fin d)) (hf : Measurable f)
    (P : Measure X) [IsProbabilityMeasure P] :
    (Option (Fin d) → ℝ) →L[ℝ] Lp ℝ 1 P :=
  LinearMap.mkContinuous
    { toFun := fun w => (integrable_comp_finite (P := P) f hf w).toL1
        (fun x => w (f x))
      map_add' := by
        intro w v
        have h := Integrable.toL1_add (fun x => w (f x)) (fun x => v (f x))
          (integrable_comp_finite (P := P) f hf w)
          (integrable_comp_finite (P := P) f hf v)
        exact h
      map_smul' := by
        intro a w
        have h := Integrable.toL1_smul (μ := P) (fun x => w (f x))
          (integrable_comp_finite (P := P) f hf w) a
        exact h }
    (∑ _c : Option (Fin d), (1 : ℝ))
    (fun w => by
      change ‖(integrable_comp_finite (P := P) f hf w).toL1 (fun x => w (f x))‖ ≤
        (∑ _c : Option (Fin d), (1 : ℝ)) * ‖w‖
      rw [Integrable.norm_toL1]
      have hle : (∫⁻ a, edist (w (f a)) 0 ∂P) ≤
          ENNReal.ofReal (∑ c : Option (Fin d), |w c|) := by
        calc (∫⁻ a, edist (w (f a)) 0 ∂P)
            ≤ ∫⁻ _a, ENNReal.ofReal (∑ c : Option (Fin d), |w c|) ∂P := by
              refine lintegral_mono fun a => ?_
              rw [edist_dist, Real.dist_eq, sub_zero]
              refine ENNReal.ofReal_le_ofReal ?_
              exact Finset.single_le_sum (fun c _ => abs_nonneg (w c))
                (Finset.mem_univ (f a))
          _ = ENNReal.ofReal (∑ c : Option (Fin d), |w c|) * P Set.univ :=
              lintegral_const _
          _ = ENNReal.ofReal (∑ c : Option (Fin d), |w c|) := by
              rw [measure_univ, mul_one]
      calc (∫⁻ a, edist (w (f a)) 0 ∂P).toReal
          ≤ (ENNReal.ofReal (∑ c : Option (Fin d), |w c|)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ∑ c : Option (Fin d), |w c| := ENNReal.toReal_ofReal
              (Finset.sum_nonneg fun c _ => abs_nonneg (w c))
        _ ≤ (∑ _c : Option (Fin d), (1 : ℝ)) * ‖w‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun c _ => ?_
            rw [one_mul]
            exact norm_le_pi_norm w c)

/-- The map sends a profile to the `L¹` element of the composed function. -/
@[simp] theorem cellProfileLpMap_apply (f : X → Option (Fin d)) (hf : Measurable f)
    (P : Measure X) [IsProbabilityMeasure P] (w : Option (Fin d) → ℝ) :
    cellProfileLpMap f hf P w =
      (integrable_comp_finite f hf w).toL1 (fun x => w (f x)) := rfl

/-! ## Measurability in the dataset -/

/-- The cell count is measurable in the dataset. This is the finite cell-count
factorisation behind the manuscript's requirement that the released statistic
have a representative measurable on the whole dataset space. -/
theorem measurable_histogramCellCount_coe (f : X → Option (Fin d)) (hf : Measurable f)
    (c : Option (Fin d)) :
    Measurable fun S : Dataset X n => (histogramCellCount f S c : ℝ) := by
  have hg : Measurable fun x : X => if f x = c then (1 : ℝ) else 0 :=
    Measurable.ite (hf (measurableSet_singleton c)) measurable_const measurable_const
  have hfun : (fun S : Dataset X n => (histogramCellCount f S c : ℝ)) =
      fun S => ∑ i : Fin n, (fun x : X => if f x = c then (1 : ℝ) else 0) (S i) := by
    funext S
    rw [histogramCellCount_coe_eq_sum]
  rw [hfun]
  exact Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)

/-- Each coordinate of the cell profile is measurable in the dataset. -/
theorem measurable_histogramCellProfile (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (c : Option (Fin d)) :
    Measurable fun S : Dataset X n => histogramCellProfile f p S c := by
  unfold histogramCellProfile
  exact ((measurable_histogramCellCount_coe f hf c).sub_const _).const_mul _

/-- The whole cell-profile vector is measurable in the dataset. -/
theorem measurable_histogramCellProfile_pi (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) :
    Measurable fun S : Dataset X n =>
      (fun c : Option (Fin d) => histogramCellProfile f p S c) := by
  rw [measurable_pi_iff]
  exact fun c => measurable_histogramCellProfile f hf p c

/-! ## Measurability of the input map and the release -/

/-- The histogram input is measurable as a map into `L¹(P)`: it is the image of
the measurable cell-profile vector under the continuous linear map of
`cellProfileLpMap`.  No almost-everywhere identity is needed, because the input is
*by definition* the composed function. -/
theorem measurable_histogramInputL1 (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P] (γ : ℝ) :
    Measurable fun S : Dataset X n =>
      (integrable_histogramInput (P := P) f hf p γ S).toL1 (histogramInput f p γ S) := by
  have hw : Measurable fun S : Dataset X n =>
      (fun c : Option (Fin d) => γ * histogramCellProfile f p S c) := by
    rw [measurable_pi_iff]
    exact fun c => (measurable_histogramCellProfile f hf p c).const_mul γ
  have hcomp : Measurable fun S : Dataset X n =>
      cellProfileLpMap f hf P (fun c : Option (Fin d) => γ * histogramCellProfile f p S c) :=
    (cellProfileLpMap f hf P).continuous.measurable.comp hw
  have heq : (fun S : Dataset X n =>
        cellProfileLpMap f hf P (fun c : Option (Fin d) => γ * histogramCellProfile f p S c)) =
      fun S => (integrable_histogramInput (P := P) f hf p γ S).toL1
        (histogramInput f p γ S) := by
    funext S
    rw [cellProfileLpMap_apply]
    rfl
  rwa [heq] at hcomp

/-- The histogram input is measurable as a map into the manuscript's `E₀`. -/
theorem measurable_histogramTangentInput (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) (hp0 : ∀ c, p c ≠ 0) (γ : ℝ) :
    Measurable fun S : Dataset X n => histogramTangentInput f hf p hp hp0 γ S := by
  have hmem : ∀ S : Dataset X n,
      (integrable_histogramInput (P := P) f hf p γ S).toL1 (histogramInput f p γ S) ∈
        TangentL1 P := by
    intro S
    change L1.integralCLM ((integrable_histogramInput (P := P) f hf p γ S).toL1
      (histogramInput f p γ S)) = 0
    rw [← L1.integral_eq, ← MeasureTheory.integral_eq (histogramInput f p γ S)
      (integrable_histogramInput (P := P) f hf p γ S)]
    exact integral_histogramInput_eq_zero f hf p hp hp0 γ S
  have hsub : Measurable fun S : Dataset X n =>
      (⟨(integrable_histogramInput (P := P) f hf p γ S).toL1 (histogramInput f p γ S),
        hmem S⟩ : TangentL1 P) :=
    (measurable_histogramInputL1 f hf p γ).subtype_mk (h := hmem)
  have heq : (fun S : Dataset X n => histogramTangentInput f hf p hp hp0 γ S) =
      fun S => (1 / 2 : ℝ) • (⟨(integrable_histogramInput (P := P) f hf p γ S).toL1
        (histogramInput f p γ S), hmem S⟩ : TangentL1 P) := by
    funext S
    rfl
  rw [heq]
  exact (measurable_const_smul (1 / 2 : ℝ)).comp hsub

/-- Actual finite-histogram privacy from its center law alone. -/
theorem isApproxDP_histogramInput
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {Z : Type*} [MeasurableSpace Z]
    (K : ProfileKernel κ (TangentL1 P₀) Z)
    {r γ ε δ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ) (n : ℕ) :
    IsApproxDP
      (K.mechanism (fun S : Dataset X n => r •
          histogramTangentInput f hf (fun c => (P₀ (f ⁻¹' {c})).toReal)
            (fun _ => rfl)
            (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ S)
        ((measurable_histogramTangentInput f hf _ (fun _ => rfl)
          (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ).const_smul r))
      ε δ := by
  refine isApproxDP_finiteHistogramRelease K _
    (measurable_histogramTangentInput f hf _ (fun _ => rfl)
      (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ)
    r γ ε δ hr hγ hκ hκ1 hε hδ ?_ hcal
  intro S T hST
  exact dist_histogramTangentInput_le_of_adjacent f hf _
    (fun c => ENNReal.toReal_pos (hp c) (measure_ne_top _ _)) (fun _ => rfl) hγ hST

/-- The finite-histogram privacy proposition `prop:finite-histogram-profile-release`
for the input selected from an `L¹`-C¹ density-score model.

The partition, its strictly positive cell probabilities, the categorical law, the
centering in `E₀` and the single-record sensitivity are all produced from the
model; the caller supplies the profile kernel, the calibration of the scaled
sensitivity `r γ`, and the sample size.  Nothing is concluded about risk. -/
theorem isApproxDP_histogramInput_of_center
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {Z : Type*} [MeasurableSpace Z]
    (K : ProfileKernel κ (TangentL1 (M.centerLaw θ₀)) Z)
    {r γ ε δ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ) (n : ℕ) :
    IsApproxDP
      (K.mechanism (fun S : Dataset X n => r •
          histogramTangentInput f hf (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal)
            (fun _ => rfl)
            (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ S)
        ((measurable_histogramTangentInput f hf _ (fun _ => rfl)
          (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ).const_smul r))
      ε δ := by
  exact isApproxDP_histogramInput (M.centerLaw θ₀) f hf hpos hκ hκ1 K
    hr hγ hε hδ hcal n

end FormalDP
