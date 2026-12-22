import FormalDP.Probability.Datasets
import FormalDP.Probability.Counts
import FormalDP.PrivateStatistics.DPCountLatticeModulus
import FormalDP.LinearAlgebra.Euclidean

/-!
# Papers / PreciseEfficiency / Setup / DPCountChannelVector

The count-lattice input space of the transition regime: real vectors on the
alphabet carrying the half-`L¹` norm on `E_k`.
The definitions are
`E_k = {x : 𝟙ᵀx = 0}`, `‖x‖_{E_k} = ½‖x‖₁`, with count
input `H_n = η (C_n − n π₀)`.

The space and the query are needed on **both** sides of
`lem:finite-window-count-transfer`: the upper bound evaluates the change
`η (e_i − e_j)` of `H_n` in the `E_k` norm, and the lower bound identifies the
centered count lattice `x_{n,a} = γ_n (a − n π₀)` inside `E_k`
(`eq:count-replacement-distance`).  They therefore live in `Setup`, the layer
visible to `LowerBounds` and `UpperBounds` alike.

`CountChannelVector X` is a type synonym for `X → ℝ`: the synonym is needed
because `X → ℝ` already carries the product (sup) metric, and the half-`L¹`
metric must not be installed on top of it.  The additive and measurable
structures are copied from the product; the seminorm and the induced metric are
new.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Matrix

namespace FormalDP

variable {X : Type*} {n : ℕ}
/-! ## The count-lattice input space with the half-`L¹` metric

The manuscript evaluates the change `η (e_i - e_j)` in the `E_k` norm.  On the
centered lattice that norm is half the `L¹` norm, so the profile-kernel input
space of the count channel is the space of real vectors on the alphabet with
`‖u‖ = ½ ∑_a |u a|`.

`CountChannelVector X` is a type synonym for `X → ℝ`: the synonym is needed
because `X → ℝ` already carries the product (sup) metric, and the half-`L¹`
metric must not be installed on top of it.  The additive and measurable
structures are copied from the product; the seminorm and the induced metric are
new. -/

/-- Real vectors on the alphabet, carrying the manuscript's `E_k` half-`L¹`
norm. -/
def CountChannelVector (X : Type*) := X → ℝ

namespace CountChannelVector

instance instAddCommGroup (X : Type*) : AddCommGroup (CountChannelVector X) :=
  inferInstanceAs (AddCommGroup (X → ℝ))

instance instModule (X : Type*) : Module ℝ (CountChannelVector X) :=
  inferInstanceAs (Module ℝ (X → ℝ))

instance instMeasurableSpace [MeasurableSpace X] :
    MeasurableSpace (CountChannelVector X) :=
  inferInstanceAs (MeasurableSpace (X → ℝ))

/-- The half-`L¹` norm `½ ∑_a |u a|`. -/
def halfL1Norm [Fintype X] (u : CountChannelVector X) : ℝ :=
  (1 / 2) * ∑ a, |u a|

instance instNorm [Fintype X] : Norm (CountChannelVector X) :=
  ⟨halfL1Norm⟩

theorem norm_eq_halfL1Norm [Fintype X] (u : CountChannelVector X) :
    ‖u‖ = halfL1Norm u := rfl

theorem halfL1Norm_nonneg [Fintype X] (u : CountChannelVector X) :
    0 ≤ halfL1Norm u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem halfL1Norm_smul [Fintype X] (c : ℝ) (u : CountChannelVector X) :
    halfL1Norm (c • u) = ‖c‖ * halfL1Norm u := by
  have hterm : ∀ a : X, |(c • u) a| = ‖c‖ * |u a| := by
    intro a
    show |c * u a| = ‖c‖ * |u a|
    rw [abs_mul, Real.norm_eq_abs]
  show (1 / 2) * ∑ a, |(c • u) a| = ‖c‖ * ((1 / 2) * ∑ a, |u a|)
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
  ring

theorem halfL1Norm_triangle [Fintype X] (u v : CountChannelVector X) :
    halfL1Norm (u + v) ≤ halfL1Norm u + halfL1Norm v := by
  have hsum : (∑ a, |(u + v) a|) ≤ (∑ a, |u a|) + ∑ a, |v a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      show |u a + v a| ≤ |u a| + |v a|
      exact abs_add_le (u a) (v a)
  show (1 / 2) * ∑ a, |(u + v) a| ≤
    (1 / 2) * ∑ a, |u a| + (1 / 2) * ∑ a, |v a|
  linarith

theorem halfL1Norm_eq_zero_iff [Fintype X] (u : CountChannelVector X) :
    halfL1Norm u = 0 ↔ u = 0 := by
  show (1 / 2) * ∑ a, |u a| = 0 ↔ u = 0
  constructor
  · intro h
    have hsum : (∑ a, |u a|) = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · norm_num at h'
      · exact h'
    funext a
    exact abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (u a)).mp hsum a
        (Finset.mem_univ a))
  · rintro rfl
    show (1 / 2) * (∑ _a : X, |(0 : ℝ)|) = 0
    simp

/-- The half-`L¹` norm is a seminorm. -/
theorem seminormedSpaceCore [Fintype X] : SeminormedSpace.Core ℝ (CountChannelVector X) where
  norm_nonneg u := halfL1Norm_nonneg u
  norm_smul c u := by
    show halfL1Norm (c • u) = ‖c‖ * halfL1Norm u
    exact halfL1Norm_smul c u
  norm_triangle u v := by
    show halfL1Norm (u + v) ≤ halfL1Norm u + halfL1Norm v
    exact halfL1Norm_triangle u v

instance instPseudoMetricSpace [Fintype X] : PseudoMetricSpace (CountChannelVector X) :=
  PseudoMetricSpace.ofSeminormedSpaceCore (seminormedSpaceCore (X := X))

/-- The existing half-L¹ seminorm separates count vectors. -/
theorem normedSpaceCore [Fintype X] : NormedSpace.Core ℝ (CountChannelVector X) where
  toCore := seminormedSpaceCore
  norm_eq_zero_iff := halfL1Norm_eq_zero_iff

/-- This extends the existing half-L¹ metric with its normed additive
structure; the metric and topology are definitionally unchanged. -/
instance instNormedAddCommGroup [Fintype X] : NormedAddCommGroup (CountChannelVector X) :=
  NormedAddCommGroup.ofCore (normedSpaceCore (X := X))

instance instNormedSpace [Fintype X] : NormedSpace ℝ (CountChannelVector X) :=
  NormedSpace.ofCore (normedSpaceCore (X := X))

instance instFiniteDimensional [Fintype X] : FiniteDimensional ℝ (CountChannelVector X) :=
  inferInstanceAs (FiniteDimensional ℝ (X → ℝ))

/-- A matrix readout is continuous for the original half-L¹ count norm.
The Euclidean norm is used only on its output. -/
def readout [Fintype X] {m : ℕ} (T : Matrix (Fin m) X ℝ) :
    CountChannelVector X →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => WithLp.toLp 2 (T *ᵥ u)
    map_add' := by
      intro u v
      apply WithLp.ofLp_injective 2
      change T *ᵥ (u + v) = T *ᵥ u + T *ᵥ v
      exact Matrix.mulVec_add T u v
    map_smul' := by
      intro c u
      apply WithLp.ofLp_injective 2
      change T *ᵥ (c • u) = c • (T *ᵥ u)
      exact Matrix.mulVec_smul T c u }

@[simp] theorem readout_apply [Fintype X] {m : ℕ} (T : Matrix (Fin m) X ℝ)
    (u : CountChannelVector X) : readout T u = WithLp.toLp 2 (T *ᵥ u) := rfl

/-- Continuity of the readout as a function of its matrix, for the original
half-L¹ input norm. -/
theorem readout_continuous [Fintype X] {m : ℕ} :
    Continuous (readout (X := X) (m := m)) := by
  apply continuous_clm_apply.mpr
  intro u
  simp only [readout_apply]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp (by fun_prop)

/-- **The metric of the count-lattice input space is the half-`L¹` distance.**

A seminorm-built metric has `dist u v = ‖-u + v‖`; its summand is
`-u a + v a = -(u a - v a)`, so the distance is exactly the half-`L¹` distance
of the underlying vectors.  This is what allows the abstract profile-kernel
interface to be applied at `Ek = CountChannelVector X` with the manuscript's
`E_k` norm and with no extra factor. -/
theorem dist_eq_halfL1 [Fintype X] (u v : CountChannelVector X) :
    dist u v = halfL1 u v := by
  show (1 / 2) * ∑ a, |(-u + v) a| = (1 / 2) * ∑ a, |u a - v a|
  have hsum : (∑ a, |(-u + v) a|) = ∑ a, |u a - v a| := by
    apply Finset.sum_congr rfl
    intro a _
    have h1 : (-u + v) a = -(u a - v a) := by
      show -u a + v a = -(u a - v a)
      ring
    rw [h1, abs_neg]
  rw [hsum]

end CountChannelVector

/-! ## The concrete count input `H_n = η (C_n − n π₀)` -/

/-- The calibrated count input `H_n = η (C_n - n π₀)` of the manuscript: the
centered count vector of the dataset, scaled by the calibration `η`.  It is the
`centeredCountVector η π (datasetCountProfile S)` of
`PrivateStatistics/DPCountLatticeModulus.lean`, as recorded by
`countChannelQuery_eq_centeredCountVector`. -/
def countChannelQuery (η : ℝ) (π : X → ℝ) (S : Dataset X n) :
    CountChannelVector X :=
  centeredCountVector η π (datasetCountProfile S)

/-- The query is the centered count vector, coordinatewise. -/
theorem countChannelQuery_apply (η : ℝ) (π : X → ℝ) (S : Dataset X n) (a : X) :
    countChannelQuery η π S a = η * ((datasetCounts S a : ℝ) - (n : ℝ) * π a) := rfl

/-- The query is the project's centered count vector of the attained profile. -/
theorem countChannelQuery_eq_centeredCountVector (η : ℝ) (π : X → ℝ)
    (S : Dataset X n) :
    countChannelQuery η π S = centeredCountVector η π (datasetCountProfile S) := rfl

section Measurable

variable [MeasurableSpace X] [DecidableEq X] [MeasurableSingletonClass X]

/-- The count query is measurable in the dataset.  Only the count coordinates
enter, so no measurability of `π` is needed. -/
theorem measurable_countChannelQuery (η : ℝ) (π : X → ℝ) :
    Measurable (countChannelQuery η π : Dataset X n → CountChannelVector X) := by
  change Measurable fun S : Dataset X n =>
    fun a : X => η * ((datasetCounts S a : ℝ) - (n : ℝ) * π a)
  rw [measurable_pi_iff]
  intro a
  have hcount : Measurable fun S : Dataset X n => (datasetCounts S a : ℝ) := by
    have hfun : (fun S : Dataset X n => (datasetCounts S a : ℝ)) =
        fun S => ∑ i : Fin n, (if S i = a then (1 : ℝ) else 0) := by
      funext S
      rw [datasetCounts_eq_sum]
      push_cast
      rfl
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite ((measurableSet_singleton a).preimage (measurable_pi_apply i))
        measurable_const measurable_const
  exact (hcount.sub_const ((n : ℝ) * π a)).const_mul η

end Measurable

section Distance

variable [Fintype X] [DecidableEq X]

/-- **The `E_k`-norm of one replacement is exactly `η`.**

A single record replacement changes one cell count by `+1` and another by `-1`;
the two centered count vectors differ by a unit transfer, whose half-`L¹`
distance is exactly `1` (`countProfileHalfL1_eq_one_of_adjacent`).  Scaling by
`η` multiplies the distance by `|η|`, so the calibrated input moves by exactly
`|η|`: this is the manuscript's “one replacement changes `H_n` by
`η_n(e_i - e_j)`, whose `E_k`-norm is exactly `η_n`”, with no slack. -/
theorem halfL1_countChannelQuery_of_adjacent (η : ℝ) (π : X → ℝ) {S T : Dataset X n}
    (hST : Adjacent S T) :
    halfL1 (countChannelQuery η π S) (countChannelQuery η π T) = |η| := by
  rw [countChannelQuery_eq_centeredCountVector η π S,
    countChannelQuery_eq_centeredCountVector η π T, halfL1_centeredCountVector]
  have hcc : CountAdjacent (datasetCountProfile S) (datasetCountProfile T) :=
    ⟨S, T, hST, rfl, rfl⟩
  rw [countProfileHalfL1_eq_one_of_adjacent hcc, mul_one]

/-- The same identity in the `E_k` metric of `CountChannelVector`. -/
theorem dist_countChannelQuery_of_adjacent (η : ℝ) (π : X → ℝ) {S T : Dataset X n}
    (hST : Adjacent S T) :
    dist (countChannelQuery η π S) (countChannelQuery η π T) = |η| := by
  rw [CountChannelVector.dist_eq_halfL1]
  exact halfL1_countChannelQuery_of_adjacent η π hST

/-- A recordwise cell map can collapse a replacement, but cannot increase
its half-L¹ sensitivity. No injectivity or measurability is needed here. -/
theorem dist_countChannelQuery_comp_le_of_adjacent {Y : Type*}
    (η : ℝ) (π : X → ℝ) (f : Y → X) {S T : Dataset Y n} (hST : Adjacent S T) :
    dist (countChannelQuery η π (fun i => f (S i)))
      (countChannelQuery η π (fun i => f (T i))) ≤ |η| := by
  have hmap : AtMostOneChange (fun i => f (S i)) (fun i => f (T i)) := by
    intro i j hi hj
    exact ((atMostOneChange_iff S T).mpr (Or.inr hST)) i j
      (fun h => hi (congrArg f h)) (fun h => hj (congrArg f h))
  rcases (atMostOneChange_iff _ _).mp hmap with he | ha
  · rw [he, dist_self]
    exact abs_nonneg η
  · exact (dist_countChannelQuery_of_adjacent η π ha).le

end Distance

/-! ## The two metrics on `CountChannelVector X`, and its Borel structure

`CountChannelVector X` is a type synonym for `X → ℝ` (`DPCountChannelVector.lean`),
so the half-`L¹` metric (`instPseudoMetricSpace`) and the product (sup)
metric live on the *same* underlying type.  Both instances exist and instance
search does not distinguish them by the notation alone, so every statement below
names the metric it uses: the half-`L¹` one through the ambient instance of the
synonym, the product one through `piMetric`/`piTopology`.

The content is

* `piDist`, `halfL1Dist` — the product and half-`L¹` distances;
* the equivalence of the two metrics: a coordinate is `2`-Lipschitz
  (`dist_apply_le_two_mul_halfL1`) and the half-`L¹` distance is at most
  `card X / 2` times the sup distance (`halfL1_le_card_div_two_mul_piDist`),
  which makes the two topologies coincide (`isOpen_iff_isOpen_pi`);
* **`instBorelSpace`** — the `σ`-algebra induced by the half-`L¹` metric is the
  product `σ`-algebra installed at `DPCountChannelVector.lean`.

The last point is what gives the manuscript's `E_k = {x : 1ᵀx = 0}`
(`CountChannelCentered X`, `Setup/DPCountChannelLattice.lean`) a
`BorelSpace` instance for free, through `Subtype.borelSpace`: the count-channel
producers can then be fed to the profile-kernel extraction theorem, which asks
for `[BorelSpace E]` on the input space.  No new `MeasurableSpace` or
`TopologicalSpace` instance is introduced, so no instance diamond arises. -/

section TwoMetrics

namespace CountChannelVector

/-- The half-`L¹` metric, at the underlying type `X → ℝ`. -/
@[implicit_reducible] noncomputable def halfL1Metric [Fintype X] :
    PseudoMetricSpace (X → ℝ) :=
  instPseudoMetricSpace

/-- The product (sup) metric, at the underlying type `X → ℝ`. -/
@[implicit_reducible] noncomputable def piMetric [Fintype X] :
    PseudoMetricSpace (X → ℝ) :=
  pseudoMetricSpacePi (X := fun _ => ℝ)

/-- The half-`L¹` distance, recorded as the metric distance at the underlying
type. -/
noncomputable def halfL1Dist [Fintype X] (u v : X → ℝ) : ℝ :=
  @dist (X → ℝ) (@PseudoMetricSpace.toDist (X → ℝ) (halfL1Metric (X := X))) u v

/-- The product (sup) distance, recorded as the metric distance at the
underlying type. -/
noncomputable def piDist [Fintype X] (u v : X → ℝ) : ℝ :=
  @dist (X → ℝ) (@PseudoMetricSpace.toDist (X → ℝ) (piMetric (X := X))) u v

/-- The half-`L¹` metric topology, at the underlying type. -/
@[implicit_reducible] noncomputable def halfL1Topology [Fintype X] :
    TopologicalSpace (X → ℝ) :=
  @UniformSpace.toTopologicalSpace (X → ℝ)
    (@PseudoMetricSpace.toUniformSpace (X → ℝ) (halfL1Metric (X := X)))

/-- The product topology, presented as the metric topology of the sup distance.
It is definitionally the product topology (`piTopology_eq_pi`). -/
@[implicit_reducible] noncomputable def piTopology [Fintype X] :
    TopologicalSpace (X → ℝ) :=
  @UniformSpace.toTopologicalSpace (X → ℝ)
    (@PseudoMetricSpace.toUniformSpace (X → ℝ) (piMetric (X := X)))

theorem piTopology_eq_pi [Fintype X] :
    piTopology (X := X) = (Pi.topologicalSpace : TopologicalSpace (X → ℝ)) := rfl

theorem halfL1Topology_eq_inst [Fintype X] :
    halfL1Topology (X := X) =
      (inferInstanceAs (TopologicalSpace (CountChannelVector X))) := rfl

theorem halfL1Dist_eq_halfL1 [Fintype X] (u v : X → ℝ) :
    halfL1Dist u v = halfL1 u v :=
  dist_eq_halfL1 u v

theorem halfL1_nonneg [Fintype X] (u v : X → ℝ) : 0 ≤ halfL1 u v := by
  unfold halfL1
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem piDist_nonneg [Fintype X] (u v : X → ℝ) : 0 ≤ piDist u v := dist_nonneg

theorem piDist_le_iff [Fintype X] {u v : X → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    piDist u v ≤ r ↔ ∀ a, dist (u a) (v a) ≤ r :=
  dist_pi_le_iff hr

/-- Coordinate functionals are `2`-Lipschitz for the half-`L¹` distance: a
single coordinate is at most the whole sum `∑_a |u a - v a| = 2 · halfL1`. -/
theorem dist_apply_le_two_mul_halfL1 [Fintype X] (u v : X → ℝ) (a : X) :
    dist (u a) (v a) ≤ 2 * halfL1 u v := by
  have hsingle : |u a - v a| ≤ ∑ a' : X, |u a' - v a'| :=
    Finset.single_le_sum (f := fun a' => |u a' - v a'|) (fun a' _ => abs_nonneg _)
      (Finset.mem_univ a)
  rw [Real.dist_eq]
  unfold halfL1
  linarith

theorem dist_apply_le_two_mul [Fintype X] (u v : CountChannelVector X) (a : X) :
    dist (u a) (v a) ≤ 2 * dist u v := by
  rw [dist_eq_halfL1]
  exact dist_apply_le_two_mul_halfL1 u v a

/-- The coordinate functionals are continuous for the half-`L¹` topology. -/
theorem continuous_apply_halfL1 [Fintype X] (a : X) :
    Continuous (fun u : CountChannelVector X => u a) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun u v => by
    simpa using dist_apply_le_two_mul u v a).continuous

/-- The product (sup) distance is at most twice the half-`L¹` distance. -/
theorem piDist_le_two_mul_halfL1 [Fintype X] (u v : X → ℝ) :
    piDist u v ≤ 2 * halfL1 u v :=
  (piDist_le_iff (mul_nonneg (by norm_num) (halfL1_nonneg u v))).mpr fun a =>
    dist_apply_le_two_mul_halfL1 u v a

/-- The half-`L¹` distance is at most `card X / 2` times the product (sup)
distance. -/
theorem halfL1_le_card_div_two_mul_piDist [Fintype X] (u v : X → ℝ) :
    halfL1 u v ≤ (Fintype.card X : ℝ) / 2 * piDist u v := by
  have hcoord : ∀ a : X, |u a - v a| ≤ piDist u v := fun a => by
    have h := (piDist_le_iff (piDist_nonneg u v)).mp le_rfl a
    simpa only [Real.dist_eq] using h
  have hsum : (∑ a : X, |u a - v a|) ≤ ∑ _a : X, piDist u v :=
    Finset.sum_le_sum fun a _ => hcoord a
  have hconst : (∑ _a : X, piDist u v) = (Fintype.card X : ℝ) * piDist u v := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst] at hsum
  unfold halfL1
  linarith

theorem mem_ball_halfL1 [Fintype X] {x y : X → ℝ} {ε : ℝ} :
    y ∈ @Metric.ball (X → ℝ) (halfL1Metric (X := X)) x ε ↔ halfL1Dist y x < ε :=
  Iff.rfl

theorem mem_ball_pi [Fintype X] {x y : X → ℝ} {ε : ℝ} :
    y ∈ @Metric.ball (X → ℝ) (piMetric (X := X)) x ε ↔ piDist y x < ε :=
  Iff.rfl

/-- A product ball of radius `2ε / (card X + 1)` sits inside the half-`L¹` ball
of radius `ε`. -/
theorem piBall_subset_halfL1Ball [Fintype X] (x : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    {y : X → ℝ | piDist y x < 2 * ε / ((Fintype.card X : ℝ) + 1)} ⊆
      @Metric.ball (X → ℝ) (halfL1Metric (X := X)) x ε := by
  have hden : (0 : ℝ) < (Fintype.card X : ℝ) + 1 := by positivity
  have hsplit : (Fintype.card X : ℝ) / 2 * (2 * ε / ((Fintype.card X : ℝ) + 1))
      = (Fintype.card X : ℝ) * ε / ((Fintype.card X : ℝ) + 1) := by ring
  have hlt : (Fintype.card X : ℝ) * ε / ((Fintype.card X : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hden]
    nlinarith [hε]
  intro y hy
  rw [mem_ball_halfL1, halfL1Dist_eq_halfL1]
  calc halfL1 y x ≤ (Fintype.card X : ℝ) / 2 * piDist y x :=
        halfL1_le_card_div_two_mul_piDist y x
    _ ≤ (Fintype.card X : ℝ) / 2 * (2 * ε / ((Fintype.card X : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hy.le (by positivity)
    _ = (Fintype.card X : ℝ) * ε / ((Fintype.card X : ℝ) + 1) := hsplit
    _ < ε := hlt

/-- Conversely, a half-`L¹` ball of radius `δ / 2` sits inside the product ball
of radius `δ`. -/
theorem halfL1Ball_subset_piBall [Fintype X] (x : X → ℝ) {δ : ℝ} :
    @Metric.ball (X → ℝ) (halfL1Metric (X := X)) x (δ / 2) ⊆
      {y : X → ℝ | piDist y x < δ} := by
  intro y hy
  rw [mem_ball_halfL1, halfL1Dist_eq_halfL1] at hy
  calc piDist y x ≤ 2 * halfL1 y x := piDist_le_two_mul_halfL1 y x
    _ < 2 * (δ / 2) := by linarith
    _ = δ := by ring

/-- **The half-`L¹` topology and the product topology coincide.** -/
theorem isOpen_iff_isOpen_pi [Fintype X] {s : Set (X → ℝ)} :
    @IsOpen (X → ℝ) (halfL1Topology (X := X)) s ↔
      @IsOpen (X → ℝ) (piTopology (X := X)) s := by
  have h1 : @IsOpen (X → ℝ) (halfL1Topology (X := X)) s ↔
      ∀ x ∈ s, ∃ ε > 0, @Metric.ball (X → ℝ) (halfL1Metric (X := X)) x ε ⊆ s := by
    letI : PseudoMetricSpace (X → ℝ) := halfL1Metric (X := X)
    exact Metric.isOpen_iff
  have h2 : @IsOpen (X → ℝ) (piTopology (X := X)) s ↔
      ∀ x ∈ s, ∃ ε > 0, @Metric.ball (X → ℝ) (piMetric (X := X)) x ε ⊆ s := by
    letI : PseudoMetricSpace (X → ℝ) := piMetric (X := X)
    exact Metric.isOpen_iff
  rw [h1, h2]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hsub⟩ := h x hx
    exact ⟨2 * ε / ((Fintype.card X : ℝ) + 1), by positivity,
      fun y hy => hsub (piBall_subset_halfL1Ball x hε hy)⟩
  · intro h x hx
    obtain ⟨δ, hδ, hsub⟩ := h x hx
    exact ⟨δ / 2, by positivity, fun y hy => hsub (halfL1Ball_subset_piBall x hy)⟩

/-- The topology comparison at the level of the type synonym. -/
theorem isOpen_iff_isOpen_pi_inst [Fintype X] {s : Set (CountChannelVector X)} :
    IsOpen s ↔ @IsOpen (CountChannelVector X) (piTopology (X := X)) s :=
  isOpen_iff_isOpen_pi (X := X) (s := s)

/-- The half-L¹ and finite product topologies agree. -/
theorem halfL1Topology_eq_piTopology [Fintype X] :
    halfL1Topology (X := X) = piTopology (X := X) := by
  apply TopologicalSpace.ext
  funext s
  exact propext isOpen_iff_isOpen_pi

instance instSecondCountableTopology [Fintype X] :
    SecondCountableTopology (CountChannelVector X) := by
  change @SecondCountableTopology (X → ℝ) (halfL1Topology (X := X))
  rw [halfL1Topology_eq_piTopology]
  infer_instance

instance instT2Space [Fintype X] : T2Space (CountChannelVector X) := by
  change @T2Space (X → ℝ) (halfL1Topology (X := X))
  rw [halfL1Topology_eq_piTopology]
  infer_instance

/-- **The product `σ`-algebra is contained in the half-`L¹` Borel
`σ`-algebra**, since the coordinate functionals are continuous. -/
theorem pi_le_borel [Fintype X] :
    MeasurableSpace.pi ≤ borel (CountChannelVector X) := by
  refine iSup_le fun a => ?_
  exact MeasurableSpace.comap_le_iff_le_map.2 (continuous_apply_halfL1 a).borel_measurable

/-- **The Borel `σ`-algebra of the half-`L¹` metric is the product
`σ`-algebra.**

The identity is a measurable embedding (the `σ`-algebras are the product ones
by definition) whose induced topology is the half-`L¹` topology
(`isOpen_iff_isOpen_pi`).  This is the `BorelSpace` instance of the count
channel; it gives `BorelSpace (CountChannelCentered X)` through
`Subtype.borelSpace` and creates no `MeasurableSpace`/`TopologicalSpace`
instance, hence no diamond. -/
instance instBorelSpace [Fintype X] [MeasurableSpace X] :
    BorelSpace (CountChannelVector X) := by
  refine ⟨le_antisymm pi_le_borel ?_⟩
  rw [borel]
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  have hpi : @IsOpen (X → ℝ) (Pi.topologicalSpace : TopologicalSpace (X → ℝ)) s :=
    (isOpen_iff_isOpen_pi_inst (s := s)).mp hs
  exact hpi.measurableSet

/-- The Borel `σ`-algebra of the half-`L¹` metric is the product `σ`-algebra
installed at `DPCountChannelVector.lean`. -/
theorem borel_eq_instMeasurableSpace [Fintype X] [MeasurableSpace X] :
    borel (CountChannelVector X) = CountChannelVector.instMeasurableSpace :=
  BorelSpace.measurable_eq.symm

end CountChannelVector

end TwoMetrics

end FormalDP

end
