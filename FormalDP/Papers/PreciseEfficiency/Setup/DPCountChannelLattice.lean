import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelVector
import FormalDP.PrivateStatistics.DPFiniteAlphabetCountKernel
import FormalDP.PrivateStatistics.DPCountReadout
import FormalDP.Probability.CountLattice

/-!
# Papers / PreciseEfficiency / Setup / DPCountChannelLattice

The count-lattice density input of `lem:finite-window-count-transfer`
has the following form.

> Because `π₀` is in the simplex interior, `γ_n → 0`, and `nγ_n → ∞`, the count
> lattices are asymptotically dense in `E_k`, **uniformly on compact sets**.
> Indeed, round the first `k−1` coordinates of `nπ₀ + x/γ_n` and use the last
> coordinate to restore the total count.  The required perturbation is `O(1)`,
> and all counts remain positive on each fixed compact set for large `n`.

This is the `CountLatticeShadowing` hypothesis of
`FormalDP.eventually_forall_le_of_lattice_shadowing`
(`PrivateStatistics/DPFiniteAlphabetCountKernel.lean`), instantiated at the
manuscript's concrete lattice.  Together with items 2 and 3 below it supplies
the input of the diagonal-extraction step of the lower-bound half of the lemma.

## Which space is `E_k` — a correction

`FormalDP.CountChannelVector X = (X → ℝ)` with `‖u‖ = ½ ∑_a |u a|` was introduced in
`UpperBounds/DP/CountChannelRelease.lean` as the local stand-in for the
manuscript's `E_k`.  It is **strictly larger** than `E_k`, and the difference
matters here: the manuscript's lattice

> `Λ_n = {γ_n (a − n π₀) : a ∈ ℕ^k, 1ᵀa = n}`

satisfies `∑_a u a = γ_n (n − n·1) = 0` for every one of its points, i.e.
`Λ_n ⊆ {u : ∑_a u a = 0}`.  Consequently for any `x` with `∑_a x a = s ≠ 0` and
any lattice point `u`,

> `½ ‖u − x‖₁ ≥ ½ |∑_a u a − ∑_a x a| = |s|/2`,

so the lattice cannot become dense near `x`: the “uniformly on compact sets”
sentence is **false** on `CountChannelVector X` (take `C₀ = {x}`, a compact set).
It is true on the zero-sum hyperplane, which is exactly the manuscript's own
definition `E_k = {x ∈ ℝ^k : 1ᵀx = 0}`,
`‖x‖_{E_k} = ½‖x‖₁`.  Accordingly the input space used below is

* `FormalDP.CountChannelCentered X = {u : CountChannelVector X // ∑_a u a = 0}`,

a subtype of `CountChannelVector X`, so its metric is the half-`L¹` metric
(`CountChannelCentered.dist_eq_halfL1`) and its Borel structure is inherited.
The count query `H_n = η_n (C_n − n π₀)` does land in it, since
`∑_a (C_n(a) − n π₀(a)) = n − n = 0`; that is
`countChannelQuery_mem_countChannelCentered` below.  This is *not* a weakening
of the manuscript, which never leaves `E_k`.

## What is formalized here

### Density of the lattice

* `FormalDP.CountChannelCentered` — the manuscript's `E_k`, with the half-`L¹`
  metric (`dist_eq_halfL1`, `norm_eq_halfL1Norm`) and the coordinate bound
  `abs_apply_sub_le` (coordinate functionals are `2`-Lipschitz), which is how
  compactness of `C₀` is turned into a bound on the coordinates.
* `FormalDP.exists_datasetCountProfile_of_sum_equiv` — a count vector `c : X → ℕ`
  with `∑ c = n` is an attainable count profile; this is
  `exists_datasetCountProfile_of_sum` (`Probability/CountLattice.lean`)
  transported along an arbitrary labelling `e : X ≃ Fin (m+1)`.  This is the
  index bookkeeping the manuscript's “round the first `k−1` coordinates and use
  the last coordinate to restore the total count” needs.
* `FormalDP.countLatticeCountsEquiv` with `sum_countLatticeCountsEquiv` and
  `halfL1_error_countLatticeCountsEquiv` — a direct transport of
  `countLatticeCounts`, `countLatticeCounts_sum` and
  `countLatticeHalfL1Approximation` along `e`.  The error bound is stated in the
  **un-normalised** form `½ ∑_a |n p_a − c_a| ≤ m`, which is what the distance
  computation consumes; `m = k − 1` is the manuscript's `O(1)`.
* `FormalDP.countChannelLatticePoint`, `FormalDP.countChannelLattice` — the lattice
  `Λ_n = {γ_n (a − n π₀)}` as the range of `c ↦ γ_n (c − n π₀)` over attainable
  count profiles, with `countChannelLatticePoint_dist`: the lattice distance is
  `γ_n · r(c,c')`, i.e. `eq:count-replacement-distance` on the `E_k` side.
* `FormalDP.countChannelShadow`, `FormalDP.countChannelShadowProfile` — the rounding
  rule of the manuscript.  A fallback to the rounding of `π₀` keeps the map
  total when some coordinate of the target is negative, i.e. away from the
  region where “all counts remain positive”; that region is exactly what the
  compact-set restriction buys.
* `FormalDP.countChannelLatticeShadowing` — the `CountLatticeShadowing` instance,
  i.e. the density input of step 2b.
* `FormalDP.countChannelShadow_dist_le`, `countChannelShadow_eventually_close` — the
  quantitative density statement `dist (shadow n x) x ≤ |γ_n| · m`, uniform over
  every `x` whose target has non-negative coordinates; on a compact `C₀` this is
  eventually all of `C₀`.
* `FormalDP.tendsto_countChannelShadow` — pointwise density, hence density
  everywhere on `E_k`, and uniform on compact sets.

`uniform_dense` states the **compact-uniform** form, which is the
manuscript's claim and the strongest true form on `E_k`; the full-space version
is false, by the argument above.  `π₀ > 0` and `nγ_n → ∞` are used exactly in
`countChannelShadow_eventually_close` (see its docstring).

### Item 2 — the abstract kernel `Q` at the concrete count readout

* `FormalDP.countChannelLatticeProfile` (+ `_spec`) — the inverse of the lattice map
  on `Λ_n`: the count profile whose lattice point is a given `x ∈ Λ_n`, and
  `FormalDP.countChannelLatticeIndex` (+ `_spec`) — the total version of it (the
  abstract `Q` of step 2b is a function on all of `E_k`; off `Λ_n` only a
  fallback is needed, and it is never used).
* `FormalDP.countChannelLatticeReadoutLaw` — the abstract `Q : ℕ → E_k → ProbabilityMeasure Z` of
  step 2b realised as `(M n).countReadoutChannel (f n) (hf n)` at
  `a n x := countChannelLatticeIndex … n x`; `countChannelLatticeReadoutLaw_readout` records
  the identification, and `countChannelLatticeReadoutLaw_probabilityTV_le_modulus` is its
  `hQmod` with `Ω = countChannelModulus`.  The `hzA` input is
  `countChannelShadow_mem_lattice` from item 1.
* `FormalDP.eventually_forall_le_of_countReadoutChannel` — step 2b at the concrete
  lattice, obtained from `eventually_forall_le_of_countLatticeShadowing`.

### Item 3 — the `limsup` shape consumed by the diagonal extraction

* `FormalDP.limsup_probabilityTV_countReadout_le_modulus` — the
  `limsup` total-variation bound whose *shape* is the `hTV` input of
  `exists_common_profile_subseq_dense_kernel_of_approximating_family`
  (`PrivateStatistics/CompactProfileSelection.lean`), with `Ω` in place of
  `ω_κ = dpProfileOmega κ`.

## What is *not* here

The `hconv` producer, i.e. the sharp diagonal step 2a, needs the eventwise chain
coefficients `(e^{r_n ε_n}, D_n(r_n))` of `eq:multinomial-group-privacy` at the
specific pairs of lattice points, together with their limits `e^{κd}` and
`Δ_κ(d)`.  That is a *sharp* companion of
`Mechanism.countReadoutChannel_probabilityTV_le_modulus`; the crude modulus `Ω`
used here only dominates the profile modulus
(`dpProfileOmega_le_countChannelModulus`), so it is strictly weaker than what
`..._of_approximating_family` demands.  See the docstring of
`limsup_probabilityTV_countReadout_le_modulus` for the exact recipe.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix BigOperators ENNReal Topology BoundedContinuousFunction

namespace FormalDP

/-! ## A. The manuscript's `E_k = {x : 1ᵀx = 0}` with `‖x‖ = ½‖x‖₁` -/

/-- The manuscript’s `E_k = {x ∈ ℝ^k : 1ᵀx = 0}`
is realised as the zero-sum subtype of the
half-`L¹` space `CountChannelVector X`.  The count lattice `{γ_n (a − n π₀)}`
lives in this subspace, and it is the largest subspace on which that lattice is
asymptotically dense. -/
abbrev CountChannelCentered (X : Type*) [Fintype X] :=
  {u : CountChannelVector X // ∑ a, u a = 0}

namespace CountChannelCentered

variable {X : Type*} [Fintype X]

instance instZero : Zero (CountChannelCentered X) :=
  ⟨⟨0, by apply Finset.sum_eq_zero; intro a _; rfl⟩⟩

/-- The existing zero-sum subtype is a genuine submodule of the same
half-L¹ ambient space. Its inherited metric is unchanged. -/
def submodule : Submodule ℝ (CountChannelVector X) where
  carrier := {u | ∑ a, u a = 0}
  zero_mem' := by
    apply Finset.sum_eq_zero
    intro a _
    rfl
  add_mem' := by
    intro x y hx hy
    change ∑ a, (x a + y a) = 0
    erw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    change ∑ a, c * x a = 0
    erw [← Finset.mul_sum, hx, mul_zero]

instance instNormedAddCommGroup : NormedAddCommGroup (CountChannelCentered X) :=
  inferInstanceAs (NormedAddCommGroup (submodule (X := X)))

instance instNormedSpace : NormedSpace ℝ (CountChannelCentered X) :=
  inferInstanceAs (NormedSpace ℝ (submodule (X := X)))

instance instFiniteDimensional : FiniteDimensional ℝ (CountChannelCentered X) :=
  inferInstanceAs (FiniteDimensional ℝ (submodule (X := X)))

/-- Restrict a full-count matrix to the original zero-sum half-L¹ space. -/
def readout {m : ℕ} (T : Matrix (Fin m) X ℝ) : CountChannelCentered X →L[ℝ] E m :=
  (CountChannelVector.readout T).comp (submodule (X := X)).subtypeL

@[simp] theorem readout_apply {m : ℕ} (T : Matrix (Fin m) X ℝ) (u : CountChannelCentered X) :
    readout T u = WithLp.toLp 2 (T *ᵥ u.val) := rfl

theorem readout_continuous {m : ℕ} : Continuous (readout (X := X) (m := m)) :=
  CountChannelVector.readout_continuous.clm_comp continuous_const

@[simp] theorem zero_apply (a : X) :
    ((0 : CountChannelCentered X) : CountChannelVector X) a = 0 :=
  rfl

/-- The metric of `E_k` is the half-`L¹` metric of the ambient space. -/
theorem dist_eq_halfL1 (u v : CountChannelCentered X) : dist u v = halfL1 u.1 v.1 := by
  rw [Subtype.dist_eq, CountChannelVector.dist_eq_halfL1]

/-- The `E_k` norm is the half-`L¹` norm. -/
theorem norm_eq_halfL1Norm (u : CountChannelCentered X) :
    ‖u.1‖ = CountChannelVector.halfL1Norm u.1 :=
  CountChannelVector.norm_eq_halfL1Norm u.1

/-- **Coordinate functionals are `2`-Lipschitz on `E_k`.**  This is the
manuscript's coordinate estimate behind `‖x_{n,a}‖_{E_k}`; it is what turns
compactness of `C₀` into a bound on the coordinates of `x`. -/
theorem abs_apply_sub_le (u v : CountChannelCentered X) (a : X) :
    |u.1 a - v.1 a| ≤ 2 * dist u v := by
  have hsingle : |u.1 a - v.1 a| ≤ ∑ a' : X, |u.1 a' - v.1 a'| :=
    Finset.single_le_sum (f := fun a' => |u.1 a' - v.1 a'|)
      (fun a' _ => abs_nonneg _) (Finset.mem_univ a)
  rw [dist_eq_halfL1]
  unfold halfL1
  linarith

/-- Every point of `E_k` is a zero-sum vector. -/
theorem sum_eq_zero (u : CountChannelCentered X) : ∑ a, u.1 a = 0 := u.2

/-- Relabelling a complete finite alphabet preserves the zero-sum space and
its exact half-L¹ privacy norm. No category is merged or discarded. -/
def reindex {Y : Type*} [Fintype Y] (e : X ≃ Y) :
    CountChannelCentered X ≃ₗᵢ[ℝ] CountChannelCentered Y where
  toFun u := ⟨fun y => u.val (e.symm y), (e.symm.sum_comp u.val).trans u.property⟩
  invFun v := ⟨fun x => v.val (e x), (e.sum_comp v.val).trans v.property⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    exact congrArg u.val (e.symm_apply_apply x)
  right_inv v := by
    apply Subtype.ext
    funext y
    exact congrArg v.val (e.apply_symm_apply y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change (1/2 : ℝ) * ∑ y, |u.val (e.symm y)| = (1/2 : ℝ) * ∑ x, |u.val x|
    exact congrArg (fun z : ℝ => (1/2 : ℝ) * z)
      (e.symm.sum_comp (fun x => |u.val x|))

@[simp] theorem reindex_apply {Y : Type*} [Fintype Y] (e : X ≃ Y)
    (u : CountChannelCentered X) (y : Y) :
    (reindex e u).val y = u.val (e.symm y) := rfl

@[simp] theorem reindex_symm_apply {Y : Type*} [Fintype Y] (e : X ≃ Y)
    (v : CountChannelCentered Y) (x : X) :
    ((reindex e).symm v).val x = v.val (e x) := rfl

end CountChannelCentered

variable {X : Type*}

/-- The count query `H_n = η (C_n − n π₀)` of the manuscript lies in `E_k`: the
centered counts sum to `n − n·1 = 0`. -/
theorem countChannelQuery_mem_countChannelCentered [Fintype X]
    {n : ℕ} (η : ℝ) (π : X → ℝ) (hπ : ∑ a, π a = 1) (S : Dataset X n) :
    ∑ a, countChannelQuery η π S a = 0 := by
  have hcounts : (∑ a : X, ((datasetCounts S a : ℕ) : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_sum, datasetCounts_sum]
  have hinner : (∑ a : X, ((datasetCounts S a : ℝ) - (n : ℝ) * π a)) = 0 := by
    rw [Finset.sum_sub_distrib, hcounts, ← Finset.mul_sum, hπ, mul_one, sub_self]
  simp only [countChannelQuery_apply]
  rw [← Finset.mul_sum, hinner, mul_zero]

/-! ## B. Rounding a target probability vector on a general finite alphabet

`Probability/CountLattice.lean` rounds `p : Fin (m+1) → ℝ` by flooring the first
`m` coordinates and letting the last absorb the remainder.  The alphabet of the
count channel is an arbitrary finite type `X`, so the transport below is needed;
it is exactly the manuscript's index bookkeeping. -/

section Rounding

variable {X : Type*} [Fintype X] {m : ℕ}

/-- The count vector obtained by rounding the target `p` along the labelling
`e : X ≃ Fin (m+1)`: every coordinate but the last is floored, and the last
absorbs the remaining integer mass. -/
def countLatticeCountsEquiv (e : X ≃ Fin (m + 1)) (n : ℕ) (p : X → ℝ) : X → ℕ :=
  fun a => countLatticeCounts m n (fun i => p (e.symm i)) (e a)

/-- The transported rounding has exactly the requested sample size. -/
theorem sum_countLatticeCountsEquiv (e : X ≃ Fin (m + 1)) {n : ℕ} {p : X → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    ∑ a, countLatticeCountsEquiv e n p a = n := by
  have hp' : ∀ i : Fin (m + 1), 0 ≤ p (e.symm i) := fun i => hp _
  have hsum' : ∑ i : Fin (m + 1), p (e.symm i) = 1 :=
    (Fintype.sum_equiv e.symm (fun i : Fin (m + 1) => p (e.symm i)) p (fun _ => rfl)).trans hsum
  have htrans : (∑ a : X, countLatticeCountsEquiv e n p a)
      = ∑ i : Fin (m + 1), countLatticeCounts m n (fun i => p (e.symm i)) i :=
    Fintype.sum_equiv e (fun a : X => countLatticeCounts m n (fun i => p (e.symm i)) (e a))
      (fun i => countLatticeCounts m n (fun i => p (e.symm i)) i) (fun _ => rfl)
  rw [htrans]
  exact countLatticeCounts_sum hp' hsum'

/-- **The rounding error of the transported lattice.**  In the un-normalised
form `½ ∑_a |n p_a − c_a| ≤ m ≤ k` this is the manuscript's “the required
perturbation is `O(1)`”: with `p = π₀ + x/(nγ_n)` the error is bounded by the
constant `m = k − 1`, uniformly in `n` and in `x`. -/
theorem halfL1_error_countLatticeCountsEquiv (e : X ≃ Fin (m + 1)) {n : ℕ} (hn : 0 < n)
    {p : X → ℝ} (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    (1 / 2) * ∑ a, |(n : ℝ) * p a - (countLatticeCountsEquiv e n p a : ℝ)| ≤ (m : ℝ) := by
  have hp' : ∀ i : Fin (m + 1), 0 ≤ p (e.symm i) := fun i => hp _
  have hsum' : ∑ i : Fin (m + 1), p (e.symm i) = 1 :=
    (Fintype.sum_equiv e.symm (fun i : Fin (m + 1) => p (e.symm i)) p (fun _ => rfl)).trans hsum
  have hmain := countLatticeHalfL1Approximation (m := m) (n := n) hn
    ⟨fun i => p (e.symm i), hp', hsum'⟩
  have htrans : (∑ i : Fin (m + 1),
        |p (e.symm i) - (countLatticeCounts m n (fun i => p (e.symm i)) i : ℝ) / n|)
      = ∑ a : X, |p a - (countLatticeCountsEquiv e n p a : ℝ) / n| := by
    refine Fintype.sum_equiv e.symm
      (fun i : Fin (m + 1) =>
        |p (e.symm i) - (countLatticeCounts m n (fun i => p (e.symm i)) i : ℝ) / n|)
      (fun a : X => |p a - (countLatticeCountsEquiv e n p a : ℝ) / n|) (fun i => ?_)
    simp only [countLatticeCountsEquiv, Equiv.apply_symm_apply]
  rw [htrans] at hmain
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnmul : (n : ℝ) * ∑ a : X, |p a - (countLatticeCountsEquiv e n p a : ℝ) / n|
      = ∑ a : X, |(n : ℝ) * p a - (countLatticeCountsEquiv e n p a : ℝ)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hkey : (n : ℝ) * (p a - (countLatticeCountsEquiv e n p a : ℝ) / n)
        = (n : ℝ) * p a - (countLatticeCountsEquiv e n p a : ℝ) := by
      field_simp
    calc (n : ℝ) * |p a - (countLatticeCountsEquiv e n p a : ℝ) / n|
        = |(n : ℝ) * (p a - (countLatticeCountsEquiv e n p a : ℝ) / n)| := by
          rw [abs_mul, abs_of_pos hnR]
      _ = |(n : ℝ) * p a - (countLatticeCountsEquiv e n p a : ℝ)| := by rw [hkey]
  calc (1 / 2) * ∑ a : X, |(n : ℝ) * p a - (countLatticeCountsEquiv e n p a : ℝ)|
      = (1 / 2) * ((n : ℝ) * ∑ a : X,
          |p a - (countLatticeCountsEquiv e n p a : ℝ) / n|) := by rw [← hnmul]
    _ = (n : ℝ) * ((1 / 2) * ∑ a : X,
          |p a - (countLatticeCountsEquiv e n p a : ℝ) / n|) := by ring
    _ ≤ (n : ℝ) * ((m : ℝ) / n) := mul_le_mul_of_nonneg_left hmain hnR.le
    _ = (m : ℝ) := by field_simp

/-- A count vector `c : X → ℕ` of total mass `n` is an attainable count profile.
This is `exists_datasetCountProfile_of_sum` (`Probability/CountLattice.lean`)
transported along the labelling `e : X ≃ Fin (m+1)`. -/
theorem exists_datasetCountProfile_of_sum_equiv (e : X ≃ Fin (m + 1)) {n : ℕ} (c : X → ℕ)
    (hc : ∑ a, c a = n) : ∃ cp : DatasetCountProfile X n, cp.val = c := by
  classical
  have hc' : ∑ i : Fin (m + 1), c (e.symm i) = n :=
    (Fintype.sum_equiv e.symm (fun i : Fin (m + 1) => c (e.symm i)) c (fun _ => rfl)).trans hc
  obtain ⟨cp', hcp'⟩ := exists_datasetCountProfile_of_sum (m := m) (n := n)
    (fun i => c (e.symm i)) hc'
  refine ⟨⟨c, ⟨fun j : Fin n => e.symm (countRepresentative cp' j), ?_⟩⟩, rfl⟩
  funext a
  have hkey : datasetCounts (fun j : Fin n => e.symm (countRepresentative cp' j)) a
      = datasetCounts (countRepresentative cp') (e a) := by
    rw [datasetCounts_eq_sum, datasetCounts_eq_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      by_cases h : countRepresentative cp' i = e a
      · rw [ite_eq_left h, ite_eq_left ((Equiv.symm_apply_eq e).mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h ((Equiv.symm_apply_eq e).mp hc))])
  rw [hkey, countRepresentative_counts cp']
  have hpt := congrFun hcp' (e a)
  rw [hpt, Equiv.symm_apply_apply]

end Rounding

/-! ## C. The count lattice, the shadow, and the density instance -/

section Lattice

variable {X : Type*} [Fintype X] {m : ℕ}

/-- The lattice point `γ_n (c − n π₀) ∈ E_k` of an attainable count profile. -/
def countChannelLatticePoint (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    {n : ℕ} (c : DatasetCountProfile X n) : CountChannelCentered X :=
  ⟨centeredCountVector (γ n) π₀ c, by
    have hsum : (∑ a : X, ((c.val a : ℕ) : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_sum, countProfile_sum]
    have hpi : (∑ a : X, (n : ℝ) * π₀ a) = (n : ℝ) := by
      rw [← Finset.mul_sum, hπ1, mul_one]
    have hdiff : (∑ a : X, ((c.val a : ℝ) - (n : ℝ) * π₀ a)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, hpi, sub_self]
    show (∑ a : X, γ n * ((c.val a : ℝ) - (n : ℝ) * π₀ a)) = 0
    rw [← Finset.mul_sum, hdiff, mul_zero]⟩

@[simp] theorem countChannelLatticePoint_val (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) {n : ℕ} (c : DatasetCountProfile X n) :
    (countChannelLatticePoint γ π₀ hπ1 c).1 = centeredCountVector (γ n) π₀ c := rfl

/-- The manuscript's count lattice `Λ_n = {γ_n (a − n π₀) : 1ᵀa = n}` as a subset
of `E_k`. -/
def countChannelLattice (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1) :
    ℕ → Set (CountChannelCentered X) :=
  fun n => Set.range (countChannelLatticePoint γ π₀ hπ1 (n := n))

theorem countChannelLatticePoint_mem (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    {n : ℕ} (c : DatasetCountProfile X n) :
    countChannelLatticePoint γ π₀ hπ1 c ∈ countChannelLattice γ π₀ hπ1 n :=
  ⟨c, rfl⟩

/-- **`eq:count-replacement-distance` on the `E_k` side.**  Two lattice points are
`γ_n · r(c,c')` apart, where `r` is half the `L¹` distance of their count
vectors — the replacement count. -/
theorem countChannelLatticePoint_dist (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    {n : ℕ} (c c' : DatasetCountProfile X n) :
    dist (countChannelLatticePoint γ π₀ hπ1 c) (countChannelLatticePoint γ π₀ hπ1 c')
      = |γ n| * countProfileHalfL1 c c' := by
  rw [CountChannelCentered.dist_eq_halfL1, countChannelLatticePoint_val,
    countChannelLatticePoint_val, halfL1_centeredCountVector]

/-- Nonzero lattice spacing identifies each attainable count profile. -/
theorem countChannelLatticePoint_injective (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) {n : ℕ} (hγ : γ n ≠ 0) :
    Function.Injective (countChannelLatticePoint γ π₀ hπ1 (n := n)) := by
  intro c c' h
  apply Subtype.ext
  funext a
  have ha := congrArg (fun x : CountChannelCentered X => x.1 a) h
  change γ n * ((c.val a : ℝ) - (n : ℝ) * π₀ a) =
    γ n * ((c'.val a : ℝ) - (n : ℝ) * π₀ a) at ha
  have hc : (c.val a : ℝ) = (c'.val a : ℝ) := by
    have hm := mul_left_cancel₀ hγ ha
    linarith
  exact_mod_cast hc

/-- The actual count lattice is a measurable embedding at every nonzero scale. -/
theorem countChannelLatticePoint_measurableEmbedding [MeasurableSpace X]
    (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    {n : ℕ} (hγ : γ n ≠ 0) :
    MeasurableEmbedding (countChannelLatticePoint γ π₀ hπ1 (n := n)) where
  injective := countChannelLatticePoint_injective γ π₀ hπ1 hγ
  measurable := measurable_of_countable _
  measurableSet_image' := fun s _ => (s.to_countable.image _).measurableSet

/-- The actual centered iid count law in the zero-sum half-L¹ space. This
is defined even at zero lattice spacing; injectivity is only needed for gluing. -/
def countChannelStateLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : ProbabilityMeasure X) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) : ProbabilityMeasure (CountChannelCentered X) :=
  ⟨(iidCountLaw (P : Measure X) n).map (countChannelLatticePoint γ π₀ hπ1 (n := n)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance⟩

/-- The count profile whose lattice point is the given `x ∈ Λ_n`; this is the
inverse of `countChannelLatticePoint` on the lattice. -/
def countChannelLatticeProfile (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    (n : ℕ) (x : CountChannelCentered X) (hx : x ∈ countChannelLattice γ π₀ hπ1 n) :
    DatasetCountProfile X n :=
  Classical.choose hx

theorem countChannelLatticeProfile_spec (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    (n : ℕ) (x : CountChannelCentered X) (hx : x ∈ countChannelLattice γ π₀ hπ1 n) :
    countChannelLatticePoint γ π₀ hπ1 (countChannelLatticeProfile γ π₀ hπ1 n x hx) = x :=
  Classical.choose_spec hx

/-- The target probability vector of the rounding rule at `x`: the vector
`nπ₀ + x/γ_n` divided by `n`, i.e. `π₀ + x/(n γ_n)`. -/
def countChannelTarget (γ : ℕ → ℝ) (π₀ : X → ℝ) (n : ℕ) (x : CountChannelCentered X) :
    X → ℝ :=
  fun a => π₀ a + x.1 a / ((n : ℝ) * γ n)

/-- The target is a probability vector, because `x ∈ E_k` is zero-sum. -/
theorem sum_countChannelTarget (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    (n : ℕ) (x : CountChannelCentered X) :
    ∑ a, countChannelTarget γ π₀ n x a = 1 := by
  have hx : (∑ a : X, x.1 a) = 0 := x.2
  simp only [countChannelTarget]
  erw [Finset.sum_add_distrib, ← Finset.sum_div, hπ1, hx, zero_div, add_zero]

theorem countChannelTarget_zero (γ : ℕ → ℝ) (π₀ : X → ℝ) (n : ℕ) (a : X) :
    countChannelTarget γ π₀ n (0 : CountChannelCentered X) a = π₀ a := by
  simp [countChannelTarget]

/-- The rounded counts of the shadow of `x`. -/
def countChannelRoundedCounts (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (n : ℕ) (x : CountChannelCentered X) : X → ℕ :=
  countLatticeCountsEquiv e n (countChannelTarget γ π₀ n x)

theorem sum_countChannelRoundedCounts (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) {n : ℕ} {x : CountChannelCentered X}
    (h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a) :
    ∑ a, countChannelRoundedCounts e γ π₀ n x a = n :=
  sum_countLatticeCountsEquiv e h (sum_countChannelTarget γ π₀ hπ1 n x)

/-- The attainable count profile of the rounded target. -/
def countChannelRoundedProfile (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X)
    (h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a) : DatasetCountProfile X n :=
  Classical.choose (exists_datasetCountProfile_of_sum_equiv e (countChannelRoundedCounts e γ π₀ n x)
    (sum_countChannelRoundedCounts e γ π₀ hπ1 h))

theorem countChannelRoundedProfile_val (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X)
    (h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a) :
    (countChannelRoundedProfile e γ π₀ hπ1 n x h).val = countChannelRoundedCounts e γ π₀ n x := by
  have hex := exists_datasetCountProfile_of_sum_equiv e
    (countChannelRoundedCounts e γ π₀ n x) (sum_countChannelRoundedCounts e γ π₀ hπ1 h)
  simpa only [countChannelRoundedProfile] using Classical.choose_spec hex

/-- The count profile indexing the shadow of `x`.  Off the region where all
counts of the target are positive we fall back to the rounding of `π₀`; that
keeps the map total without changing it where the manuscript uses it. -/
def countChannelShadowProfile (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ)
    (x : CountChannelCentered X) : DatasetCountProfile X n :=
  if h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a then
    countChannelRoundedProfile e γ π₀ hπ1 n x h
  else
    countChannelRoundedProfile e γ π₀ hπ1 n (0 : CountChannelCentered X)
      (fun a => by rw [countChannelTarget_zero]; exact hπ0 a)

/-- The lattice point shadowing `x` at stage `n`: round `nπ₀ + x/γ_n` and read
off the lattice point of the rounding. -/
def countChannelShadow (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ)
    (x : CountChannelCentered X) : CountChannelCentered X :=
  countChannelLatticePoint γ π₀ hπ1 (countChannelShadowProfile e γ π₀ hπ0 hπ1 n x)

/-- `hzA` of the abstract theorem: the shadow is a lattice point. -/
theorem countChannelShadow_mem_lattice (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X) :
    countChannelShadow e γ π₀ hπ0 hπ1 n x ∈ countChannelLattice γ π₀ hπ1 n :=
  ⟨countChannelShadowProfile e γ π₀ hπ0 hπ1 n x, rfl⟩

/-- The shadow is the lattice point of the rounded counts. -/
theorem countChannelShadow_val (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X)
    (h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a) :
    (countChannelShadow e γ π₀ hπ0 hπ1 n x).1
      = fun a => γ n * ((countChannelRoundedCounts e γ π₀ n x a : ℝ) - (n : ℝ) * π₀ a) := by
  funext a
  show centeredCountVector (γ n) π₀ (countChannelShadowProfile e γ π₀ hπ0 hπ1 n x) a = _
  rw [show countChannelShadowProfile e γ π₀ hπ0 hπ1 n x
        = countChannelRoundedProfile e γ π₀ hπ1 n x h from by
      unfold countChannelShadowProfile; rw [dite_eq_left h]]
  unfold centeredCountVector
  rw [countChannelRoundedProfile_val]

/-- **The quantitative density statement.**  Whenever all coordinates of the
target are non-negative, the shadow is within `|γ_n| · m` of `x`, where `m = k−1`
is the constant rounding error.  This is the manuscript's “the required
perturbation is `O(1)`”, made uniform in `x`. -/
theorem countChannelShadow_dist_le (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    {n : ℕ} (hγne : γ n ≠ 0) (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (hn : 0 < n) (x : CountChannelCentered X)
    (h : ∀ a, 0 ≤ countChannelTarget γ π₀ n x a) :
    dist (countChannelShadow e γ π₀ hπ0 hπ1 n x) x ≤ |γ n| * (m : ℝ) := by
  have herr := halfL1_error_countLatticeCountsEquiv e (n := n) hn h
    (sum_countChannelTarget γ π₀ hπ1 n x)
  have hterm : ∀ a : X,
      γ n * ((countChannelRoundedCounts e γ π₀ n x a : ℝ) - (n : ℝ) * π₀ a) - x.1 a
        = γ n * ((countChannelRoundedCounts e γ π₀ n x a : ℝ)
            - (n : ℝ) * countChannelTarget γ π₀ n x a) := by
    intro a
    have hne : (n : ℝ) * γ n ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hγne
    simp only [countChannelTarget]
    field_simp
    ring
  have hsum_eq : (∑ a : X, |γ n * ((countChannelRoundedCounts e γ π₀ n x a : ℝ)
        - (n : ℝ) * π₀ a) - x.1 a|)
      = ∑ a : X, |γ n| * |(n : ℝ) * countChannelTarget γ π₀ n x a
          - (countChannelRoundedCounts e γ π₀ n x a : ℝ)| := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hterm a, abs_mul, abs_sub_comm]
  rw [CountChannelCentered.dist_eq_halfL1,
    countChannelShadow_val e γ π₀ hπ0 hπ1 n x h]
  unfold halfL1
  rw [hsum_eq, ← Finset.mul_sum]
  have hfactor : (1 / 2) * (|γ n| * ∑ a : X, |(n : ℝ) * countChannelTarget γ π₀ n x a
        - (countChannelRoundedCounts e γ π₀ n x a : ℝ)|)
      = |γ n| * ((1 / 2) * ∑ a : X, |(n : ℝ) * countChannelTarget γ π₀ n x a
        - (countChannelRoundedCounts e γ π₀ n x a : ℝ)|) := by ring
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left herr (abs_nonneg _)

/-- The shadow of `x` eventually lies within `η` of `x`, uniformly on a compact
set.  `π₀ > 0` and `nγ_n → ∞` are used exactly here: they make every coordinate
of the target `π₀ + x/(nγ_n)` positive on `C₀` for large `n`, which is the
manuscript's “all counts remain positive on each fixed compact set for large
`n`”. -/
theorem countChannelShadow_eventually_close_of_tendsto (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ)
    (π₀ : X → ℝ) (hπ0 : ∀ a, 0 < π₀ a)
    (hπ1 : ∑ a, π₀ a = 1) (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    {C₀ : Set (CountChannelCentered X)} (hC₀ : IsCompact C₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ x ∈ C₀,
      dist (countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x) x ≤ η := by
  -- compactness gives a uniform bound on the coordinates of `C₀`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ C₀, dist x (0 : CountChannelCentered X) ≤ R := by
    have hcont : Continuous fun x : CountChannelCentered X => dist x (0 : CountChannelCentered X) :=
      continuous_dist.comp (continuous_id.prodMk continuous_const)
    obtain ⟨R, hR⟩ := (hC₀.image hcont).bddAbove
    exact ⟨R, fun x hx => hR ⟨x, hx, rfl⟩⟩
  -- all coordinates of the target are non-negative on `C₀` for large `n`
  have hpos : ∀ᶠ n in atTop, ∀ x ∈ C₀, ∀ a : X, 0 ≤ countChannelTarget γ π₀ n x a := by
    have ha : ∀ a : X, ∀ᶠ n in atTop, ∀ x ∈ C₀, 0 ≤ countChannelTarget γ π₀ n x a := by
      intro a
      have hbig : ∀ᶠ n : ℕ in atTop, max (2 * R / π₀ a) 1 ≤ (n : ℝ) * γ n :=
        (tendsto_atTop.mp hγn) _
      filter_upwards [hbig] with n hn
      have hdpos : 0 < (n : ℝ) * γ n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
      have hdge : 2 * R / π₀ a ≤ (n : ℝ) * γ n := le_trans (le_max_left _ _) hn
      intro x hx
      have hcoord : |x.1 a| ≤ 2 * R := by
        have hb := CountChannelCentered.abs_apply_sub_le x (0 : CountChannelCentered X) a
        rw [CountChannelCentered.zero_apply, sub_zero] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (hR x hx) (by norm_num))
      have hlow : -(2 * R) ≤ x.1 a := neg_le_of_abs_le hcoord
      have hle : -(2 * R) / ((n : ℝ) * γ n) ≤ x.1 a / ((n : ℝ) * γ n) :=
        div_le_div_of_nonneg_right hlow hdpos.le
      have hkey : (2 * R) / ((n : ℝ) * γ n) ≤ π₀ a := by
        refine (div_le_iff₀ hdpos).mpr ?_
        have h2 := (div_le_iff₀ (hπ0 a)).mp hdge
        nlinarith [h2]
      have hle' : -((2 * R) / ((n : ℝ) * γ n)) ≤ x.1 a / ((n : ℝ) * γ n) := by
        have : -(2 * R) / ((n : ℝ) * γ n) = -((2 * R) / ((n : ℝ) * γ n)) := by ring
        rwa [this] at hle
      simp only [countChannelTarget]
      linarith
    have hall : ∀ᶠ n in atTop, ∀ a : X, ∀ x ∈ C₀, 0 ≤ countChannelTarget γ π₀ n x a :=
      Filter.eventually_all.mpr ha
    filter_upwards [hall] with n hn x hx a
    exact hn a x hx
  have hnpos : ∀ᶠ n in atTop, 0 < n := by
    filter_upwards [(tendsto_atTop.mp hγn) 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_mul] at hn
        linarith
      · exact_mod_cast hpos
    exact_mod_cast hnR
  have hγsmall : ∀ᶠ n in atTop, |γ n| * (m : ℝ) ≤ η := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact Eventually.of_forall fun n => by
        rw [hm, Nat.cast_zero, mul_zero]
        exact hη.le
    · have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      have hlt : ∀ᶠ n in atTop, |γ n| < η / (m : ℝ) := by
        have h := Metric.tendsto_nhds.mp hγ (η / (m : ℝ)) (div_pos hη hmR)
        filter_upwards [h] with n hn
        rwa [Real.dist_eq, sub_zero] at hn
      filter_upwards [hlt] with n hn
      rw [lt_div_iff₀ hmR] at hn
      exact hn.le
  have hγne : ∀ᶠ n in atTop, γ n ≠ 0 := by
    filter_upwards [hγn.eventually_gt_atTop 0] with n hn
    exact fun h => by simpa [h] using hn
  filter_upwards [hpos, hnpos, hγsmall, hγne] with n hn hnn hsmall hne
  intro x hx
  exact (countChannelShadow_dist_le e γ π₀ hne (fun a => (hπ0 a).le) hπ1 hnn x
    (hn x hx)).trans hsmall

/-- Compatibility form with positivity at every index. The stronger result
`countChannelShadow_eventually_close_of_tendsto` also permits zero-budget prefixes. -/
theorem countChannelShadow_eventually_close (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ)
    (π₀ : X → ℝ) (_hγpos : ∀ n, 0 < γ n) (hπ0 : ∀ a, 0 < π₀ a)
    (hπ1 : ∑ a, π₀ a = 1) (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    {C₀ : Set (CountChannelCentered X)} (hC₀ : IsCompact C₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ x ∈ C₀,
      dist (countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x) x ≤ η :=
  countChannelShadow_eventually_close_of_tendsto e γ π₀ hπ0 hπ1 hγ hγn hC₀ hη

/-- **The density input of step 2b**, i.e. the manuscript's “the count lattices
are asymptotically dense in `E_k`, uniformly on compact sets”. -/
abbrev countChannelLatticeShadowing (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hγpos : ∀ n, 0 < γ n) (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop) :
    CountLatticeShadowing (CountChannelCentered X) where
  lattice := countChannelLattice γ π₀ hπ1
  shadow := countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1
  mem_shadow := fun n x => countChannelShadow_mem_lattice e γ π₀ (fun a => (hπ0 a).le) hπ1 n x
  uniform_dense := fun _C₀ hC₀ _η hη =>
    countChannelShadow_eventually_close e γ π₀ hγpos hπ0 hπ1 hγ hγn hC₀ hη

/-- Pointwise density of the lattice on `E_k`, hence density everywhere and
uniform density on compact sets. -/
theorem tendsto_countChannelShadow (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hγpos : ∀ n, 0 < γ n) (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    (x : CountChannelCentered X) :
    Tendsto (fun n => countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (countChannelShadow_eventually_close e γ π₀ hγpos hπ0 hπ1 hγ hγn
      (isCompact_singleton (x := x)) (by linarith : (0 : ℝ) < ε / 2))
  exact ⟨N, fun n hn => by
    have h := hN n hn x (Set.mem_singleton x)
    linarith⟩

/-- Pointwise shadowing with no restriction on finitely many initial scales. -/
theorem tendsto_countChannelShadow_of_tendsto (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    (x : CountChannelCentered X) :
    Tendsto (fun n => countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (countChannelShadow_eventually_close_of_tendsto e γ π₀ hπ0 hπ1 hγ hγn
      (isCompact_singleton (x := x)) (by linarith : (0 : ℝ) < ε / 2))
  exact ⟨N, fun n hn => by
    have h := hN n hn x (Set.mem_singleton x)
    linarith⟩

end Lattice

/-! ## D. Item 2 — the abstract kernel `Q` at the concrete count readout

The abstract theorem `eventually_forall_le_of_lattice_shadowing` takes
`Q : ℕ → E → ProbabilityMeasure Z`.  At the concrete lattice that `Q` is the
count readout `(M n).countReadoutChannel (f n) (hf n)` evaluated at the count
profile of a lattice point.  The three inputs of the abstract theorem are:

* `hzA` = `countChannelShadow_mem_lattice` (item 1),
* `hconv` = the sharp step 2a — **not** delivered here, see the module docstring,
* `hQmod` = `countChannelLatticeReadoutLaw_probabilityTV_le_modulus` below.

The indexing itself is `countChannelLatticeIndex`: the lattice map
`c ↦ γ_n (c − nπ₀)` need not be injective, so the abstract `Q` is indexed by a
*chosen* count profile of `x`, and `countChannelLatticeIndex_spec` records the
alignment `countChannelLatticePoint (index n x) = x` on `Λ_n`.  Different choices
give the same output law by `Mechanism.countReadoutChannel_factor`, so the choice
is immaterial for the modular inputs consumed below.

`eventually_forall_le_of_countReadoutChannel` then assembles step 2b at the
concrete lattice. -/

section Readout

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [PseudoMetricSpace Z] [BorelSpace Z] [Fintype X] [MeasurableSingletonClass X] {m : ℕ}

/-- A total choice of a count profile whose lattice point is `x` whenever `x`
belongs to the lattice `Λ_n`; off `Λ_n` it is the rounding of `π₀`.  Only the
value on `Λ_n` is ever used — the fallback makes the map total, as the abstract
`Q` of step 2b is a function on all of `E_k`. -/
def countChannelLatticeIndex (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ)
    (x : CountChannelCentered X) : DatasetCountProfile X n := by
  classical
  exact if hx : x ∈ countChannelLattice γ π₀ hπ1 n then
      countChannelLatticeProfile γ π₀ hπ1 n x hx
    else
      countChannelShadowProfile e γ π₀ hπ0 hπ1 n x

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **The lattice indexing.**  On `Λ_n` the chosen profile's lattice point is
`x` itself.  This is what makes the abstract kernel `Q` of step 2b well defined
up to the count-factorization of the readout. -/
theorem countChannelLatticeIndex_spec (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X)
    (hx : x ∈ countChannelLattice γ π₀ hπ1 n) :
    countChannelLatticePoint γ π₀ hπ1 (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n x) = x := by
  unfold countChannelLatticeIndex
  rw [dite_eq_left hx]
  exact countChannelLatticeProfile_spec γ π₀ hπ1 n x hx

/-- The abstract stage-`n` kernel of step 2b at the concrete count readout:
`Q n x` is the output law of `(M n)` after the readout `f n`, evaluated at the
count profile `countChannelLatticeIndex … n x` of `x`. -/
def countChannelLatticeReadoutLaw (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z)
    (hf : ∀ n, Measurable (f n)) (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ)
    (x : CountChannelCentered X) : ProbabilityMeasure Z :=
  ⟨(M n).countReadoutChannel (f n) (hf n) (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n x),
    inferInstance⟩

omit [PseudoMetricSpace Z] [BorelSpace Z] in
/-- The identification `Q n x = (M n).countReadoutChannel (f n) (hf n) (a n x)`
of the abstract theorem, with `a n x := countChannelLatticeIndex … n x`. -/
theorem countChannelLatticeReadoutLaw_readout (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z)
    (hf : ∀ n, Measurable (f n)) (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1) (n : ℕ) (x : CountChannelCentered X) :
    (countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n x : Measure Z)
      = (M n).countReadoutChannel (f n) (hf n)
          (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n x) := rfl

omit [PseudoMetricSpace Z] [BorelSpace Z] in
/-- **`hQmod` of the abstract theorem.**  On the lattice, the common modulus `Ω`
of `eq:multinomial-channel-modulus` bounds the total variation of the stage-`n`
readout laws by the `E_k` distance of the lattice points.  This is
`Mechanism.countReadoutChannel_probabilityTV_le_modulus`
(`PrivateStatistics/DPCountLatticeModulus.lean`) rewritten through
`countChannelLatticePoint_dist`, i.e. `eq:count-replacement-distance`. -/
theorem countChannelLatticeReadoutLaw_probabilityTV_le_modulus (M : (n : ℕ) → Mechanism X Y n)
    (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n)) (e : X ≃ Fin (m + 1))
    (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    {ε δ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (hγpos : ∀ n, 0 < γ n)
    (hδγ : ∀ n, δ n ≤ γ n) (hεγ : ∀ n, ε n ≤ 2 * γ n) (n : ℕ)
    (x y : CountChannelCentered X)
    (hx : x ∈ countChannelLattice γ π₀ hπ1 n) (hy : y ∈ countChannelLattice γ π₀ hπ1 n) :
    probabilityTV ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n x : ProbabilityMeasure Z) : Measure Z)
        ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n y : ProbabilityMeasure Z) : Measure Z)
      ≤ ENNReal.ofReal (countChannelModulus (dist x y)) := by
  classical
  have hdist : dist x y = γ n *
      countProfileHalfL1 (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n x)
        (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n y) := by
    conv_lhs =>
      rw [← countChannelLatticeIndex_spec e γ π₀ hπ0 hπ1 n x hx,
        ← countChannelLatticeIndex_spec e γ π₀ hπ0 hπ1 n y hy]
    rw [countChannelLatticePoint_dist, abs_of_pos (hγpos n)]
  have hmain := Mechanism.countReadoutChannel_probabilityTV_le_modulus (M n) (f n) (hf n)
    (hM n) (hε n) (hδ n) (hγpos n).le (hδγ n) (hεγ n)
    (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n x)
    (countChannelLatticeIndex e γ π₀ hπ0 hπ1 n y)
  rw [hdist]
  exact hmain

/-- **Step 2b at the concrete count lattice** (`eq:count-kernel-local-convergence`,
`lem:finite-window-count-transfer` proof). This is
`eventually_forall_le_of_countLatticeShadowing`
(`PrivateStatistics/DPFiniteAlphabetCountKernel.lean`) with

* the density input `CountLatticeShadowing` supplied by item 1,
* `Q` supplied by `countChannelLatticeReadoutLaw`,
* `hQmod` supplied by `countChannelLatticeReadoutLaw_probabilityTV_le_modulus`,
* the common modulus `Ω = countChannelModulus` of `eq:multinomial-channel-modulus`.

The remaining input `hconv` is the sharp step 2a. -/
theorem eventually_forall_le_of_countReadoutChannel (M : (n : ℕ) → Mechanism X Y n)
    (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n)) (e : X ≃ Fin (m + 1))
    (γ : ℕ → ℝ) (π₀ : X → ℝ) (hγpos : ∀ n, 0 < γ n) (hπ0 : ∀ a, 0 < π₀ a)
    (hπ1 : ∑ a, π₀ a = 1) (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    {ε δ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hδγ : ∀ n, δ n ≤ γ n) (hεγ : ∀ n, ε n ≤ 2 * γ n)
    {D : Set (CountChannelCentered X)} (hD : Dense D)
    (K : CountChannelCentered X → ProbabilityMeasure Z)
    (hconv : ∀ d ∈ D,
      Tendsto (fun n => countChannelLatticeReadoutLaw M f hf e γ π₀ (fun a => (hπ0 a).le) hπ1 n
          ((countChannelLatticeShadowing e γ π₀ hγpos hπ0 hπ1 hγ hγn).shadow n d)) atTop
        (𝓝 (K d)))
    (hKmod : ∀ x y, probabilityTV (K x : Measure Z) (K y : Measure Z) ≤
      ENNReal.ofReal (countChannelModulus (dist x y)))
    (φ : Z →ᵇ ℝ) {C₀ : Set (CountChannelCentered X)} (hC₀ : IsCompact C₀) :
    ∀ ε' > 0, ∀ᶠ n in atTop, ∀ x ∈ countChannelLattice γ π₀ hπ1 n ∩ C₀,
      |(∫ w, φ w ∂((countChannelLatticeReadoutLaw M f hf e γ π₀ (fun a => (hπ0 a).le) hπ1 n x
            : ProbabilityMeasure Z) : Measure Z))
        - ∫ w, φ w ∂(K x : Measure Z)| ≤ ε' :=
  eventually_forall_le_of_countLatticeShadowing countChannelModulus countChannelModulus_zero
    countChannelModulus_continuous.continuousAt countChannelModulus_monoOn
    (countChannelLatticeShadowing e γ π₀ hγpos hπ0 hπ1 hγ hγn) hD
    (countChannelLatticeReadoutLaw M f hf e γ π₀ (fun a => (hπ0 a).le) hπ1) K hconv
    (fun n x y hx hy =>
      countChannelLatticeReadoutLaw_probabilityTV_le_modulus M f hf e γ π₀ (fun a => (hπ0 a).le) hπ1 hM hε hδ
        hγpos hδγ hεγ n x y hx hy)
    hKmod φ hC₀

/-! ## E. Item 3 — the `limsup` shape consumed by the diagonal extraction

`exists_common_profile_subseq_dense_kernel_of_approximating_family`
(`PrivateStatistics/CompactProfileSelection.lean`) needs

> `hTV : ∀ θ d, limsup (fun n => probabilityTV (ν θ n) (μD d n)) atTop
>          ≤ ENNReal.ofReal (ω_κ (dist (a θ) (d : E)))`.

The lemma below has exactly that shape, with the finite-`n` laws of step 2b and
with `Ω = countChannelModulus` in place of `ω_κ = dpProfileOmega κ`.  Since the
crude `Ω` does not by itself produce the sharp `ω_κ` — only
`dpProfileOmega_le_countChannelModulus` holds — the *sharp* step 2a (the
eventwise chain coefficients `(e^{r_n ε_n}, D_n(r_n))` of
`eq:multinomial-group-privacy` and their limits `e^{κd}`, `Δ_κ(d)`) remains a
named gap; see `eq:count-kernel-local-convergence` and the module docstring.

In particular this replaces the `Bool`-only chain of
`PrivateStatistics/DPConditionalCount.lean` consisting of
`Mechanism.countReadoutChannel_probabilityTV_toReal_le_scaled_distance`
(its `Bool`-specialised shortest-replacement estimate through
`dpBernoulliScaledCount_distance_eq_gamma_mul_natAbs`) and the resulting
`hineq` inside `exists_common_conditional_count_profile_subseq_dense_kernel`
(which is stated for `Mechanism Bool Y n` and `DatasetCountProfile Bool n`).
The general-`X` replacement here is
`countChannelLatticeReadoutLaw_probabilityTV_le_modulus`, whose modulus is the crude `Ω`. -/

omit [PseudoMetricSpace Z] [BorelSpace Z] in
/-- **The `limsup` total-variation bound at the concrete count lattice.**  For
lattice sequences `A_n → a`, `B_n → b`, the total variation of the stage-`n`
count readouts has `limsup` at most `Ω (dist a b)`, where `Ω` is the common
modulus `eq:multinomial-channel-modulus`.  Taking `A_n := countChannelShadow … a`
and `B_n := countChannelShadow … b` (with `hA`, `hB` from
`countChannelShadow_mem_lattice` and the limits from `tendsto_countChannelShadow`)
turns this into the `hTV` shape above. -/
theorem limsup_probabilityTV_countReadout_le_modulus (M : (n : ℕ) → Mechanism X Y n)
    (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n)) (e : X ≃ Fin (m + 1))
    (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ0 : ∀ a, 0 ≤ π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    {ε δ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (hγpos : ∀ n, 0 < γ n)
    (hδγ : ∀ n, δ n ≤ γ n) (hεγ : ∀ n, ε n ≤ 2 * γ n)
    {A B : ℕ → CountChannelCentered X}
    (hA : ∀ n, A n ∈ countChannelLattice γ π₀ hπ1 n)
    (hB : ∀ n, B n ∈ countChannelLattice γ π₀ hπ1 n)
    {a b : CountChannelCentered X} (hAlim : Tendsto A atTop (𝓝 a))
    (hBlim : Tendsto B atTop (𝓝 b)) :
    limsup (fun n => probabilityTV
        ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n (A n) : ProbabilityMeasure Z) : Measure Z)
        ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n (B n) : ProbabilityMeasure Z) : Measure Z))
      atTop ≤ ENNReal.ofReal (countChannelModulus (dist a b)) := by
  have hpointwise : ∀ n, probabilityTV
      ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n (A n) : ProbabilityMeasure Z) : Measure Z)
      ((countChannelLatticeReadoutLaw M f hf e γ π₀ hπ0 hπ1 n (B n) : ProbabilityMeasure Z) : Measure Z)
      ≤ ENNReal.ofReal (countChannelModulus (dist (A n) (B n))) :=
    fun n => countChannelLatticeReadoutLaw_probabilityTV_le_modulus M f hf e γ π₀ hπ0 hπ1 hM hε hδ
      hγpos hδγ hεγ n (A n) (B n) (hA n) (hB n)
  refine (Filter.limsup_le_limsup (Eventually.of_forall hpointwise)).trans (le_of_eq ?_)
  have hdist : Tendsto (fun n => dist (A n) (B n)) atTop (𝓝 (dist a b)) := hAlim.dist hBlim
  have hmod : Tendsto (fun n => countChannelModulus (dist (A n) (B n))) atTop
      (𝓝 (countChannelModulus (dist a b))) :=
    countChannelModulus_continuous.continuousAt.tendsto.comp hdist
  have hlim : Tendsto
      (fun n => ENNReal.ofReal (countChannelModulus (dist (A n) (B n)))) atTop
      (𝓝 (ENNReal.ofReal (countChannelModulus (dist a b)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmod
  exact hlim.limsup_eq

end Readout

end FormalDP
