import FormalDP.PrivateStatistics.DPConditionalCount
import FormalDP.Privacy.DPProfile

/-!
# Count-lattice geometry and the multinomial channel modulus

This file formalizes the two-step counting argument in the lower-bound proof of
`lem:finite-window-count-transfer` (transition regime, `0 < λ < ∞`):

* `eq:count-replacement-distance` — the minimum number of single-record
  replacements between two finite-alphabet count vectors is half their `L¹`
  distance, and the half-`L¹` distance of the corresponding centered mass
  vectors scales by the lattice spacing.  This is done for a general finite
  alphabet, not only `Bool`.
* `eq:multinomial-group-privacy` / `eq:multinomial-channel-modulus` — the
  ordered group-privacy inequalities for a `⌈r⌉`-step chain turn into a total
  variation modulus `Ω(d) = 1 ∧ (e^{2d} - 1 + d e^{2d})` as long as the
  scaled budgets satisfy `ε ≤ 2γ` and `δ ≤ γ`.
* the limit identification of `eq:multinomial-group-privacy`: under the
  transition-regime scalings of `eq:all-regime-limits` the chain factor
  converges to `e^{κd}` and the chain defect to `Δ_κ(d)`, reusing the project's
  existing `dpProfileDelta`.

## Main declarations

* `FormalDP.countSurplus`, `FormalDP.countSurplus_cast_eq_halfL1`
* `FormalDP.countProfileReach_countSurplus`,
  `FormalDP.exists_countProfileReach_halfL1`,
  `FormalDP.countProfileHalfL1_le_of_reach`
* `FormalDP.centeredCountVector`, `FormalDP.halfL1`,
  `FormalDP.halfL1_centeredCountVector`
* `FormalDP.countChannelModulus`, `FormalDP.approxDPDefect_geom_le`,
  `FormalDP.probabilityTV_le_of_chain_bounds`,
  `FormalDP.Mechanism.countReadoutChannel_probabilityTV_le_modulus`
* `FormalDP.tendsto_natCast_mul_of_tendsto`,
  `FormalDP.tendsto_delta_ratio_of_tendsto_kappa`,
  `FormalDP.tendsto_approxDPGeom_of_tendsto`,
  `FormalDP.tendsto_approxDPGeom_of_tendsto_of_delta_ratio`,
  `FormalDP.dpProfileDelta_le_mul_exp`

## Relation to the manuscript

With `x_{n,a} = γ_n (a - n π₀)` and the count lattice
`a ∈ A_n = {a ∈ ℤ_{≥0}^k : 1ᵀa = n}`, the intended reading of
`halfL1 (centeredCountVector γ π c) (centeredCountVector γ π c')` is
`‖x_{n,a} - x_{n,a'}‖_{E_k}` of `eq:count-replacement-distance`.  **This is a
documented reading, not a formalized identification**: the project's `E_k`
objects (`dpPartitionProfileSpace`, `dpPartitionCellHalfNorm`) live in
`Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition.lean`, and the six
shared libraries (including `PrivateStatistics`) may not import `Papers`, so
`halfL1` below is a local copy of the half-`L¹` formula whose link to `E_k` is
recorded only in this comment.

The scalar `Δ_κ` of `eq:multinomial-group-privacy` is the project's existing
`FormalDP.dpProfileDelta κ d = (1 - κ) ∫_0^d e^{κ s} ds`, matching
`eq:limit-defect-profile`.  The manuscript's standing regime assumptions are
given in `eq:all-regime-limits`, namely
`γ_n → 0`, `τ_n → ∞`, `κ_n → κ ∈ [0,1]`, `λ_n → λ ∈ [0,∞)`, where the
privacy coordinates `eq:privacy-coordinates`
give `κ_n = (e^{ε_n} - 1)/γ_n` and `γ_n = e^{ε_n} - 1 + δ_n`.  The definition
of `γ_n` then forces `δ_n / γ_n = 1 - κ_n → 1 - κ`, which is why the
chain-defect limit lands on `Δ_κ` rather than on the integral profile `φ_κ`
itself.  In this file that forcing step is the lemma
`FormalDP.tendsto_delta_ratio_of_tendsto_kappa`, which takes the scale identity
`γ_n = e^{ε_n} - 1 + δ_n` as a hypothesis instead of importing the `Papers`-layer
`dpGamma`/`dpKappa`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-! ## A. Shortest count-replacement chains and half-`L¹` distance -/

/-- Surplus mass of a count profile over another one, i.e. the sum of the
positive coordinate differences.  Truncated subtraction keeps every zero-count
endpoint exact. -/
def countSurplus (c c' : DatasetCountProfile X n) : ℕ :=
  ∑ x, (c.val x - c'.val x)

omit [DecidableEq X] in
@[simp] theorem countSurplus_self (c : DatasetCountProfile X n) : countSurplus c c = 0 := by
  simp [countSurplus]

private theorem abs_natCast_sub (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = ((a - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have h' : a ≤ b := le_of_lt (not_le.mp h)
    rw [Nat.cast_sub h', Nat.sub_eq_zero_of_le h', Nat.cast_zero, zero_add,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h'))]
    ring

private theorem natCast_sub_eq_pos_sub_neg (a b : ℕ) :
    (a : ℝ) - (b : ℝ) = ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero]
  · have h' : a ≤ b := le_of_lt (not_le.mp h)
    rw [Nat.cast_sub h', Nat.sub_eq_zero_of_le h', Nat.cast_zero]
    ring

omit [DecidableEq X] in
/-- The total surplus of one count profile over another is half the `L¹`
distance, because both profiles carry the same total mass `n`. -/
theorem countSurplus_cast_eq_halfL1 (c c' : DatasetCountProfile X n) :
    (countSurplus c c' : ℝ) = countProfileHalfL1 c c' := by
  have hcast : ∀ x : X, (c.val x : ℝ) - (c'.val x : ℝ) =
      ((c.val x - c'.val x : ℕ) : ℝ) - ((c'.val x - c.val x : ℕ) : ℝ) :=
    fun x => natCast_sub_eq_pos_sub_neg _ _
  have hsumc : (∑ x, (c.val x : ℝ)) = (n : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) (countProfile_sum c)
    simpa [Nat.cast_sum] using this
  have hsumc' : (∑ x, (c'.val x : ℝ)) = (n : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) (countProfile_sum c')
    simpa [Nat.cast_sum] using this
  have hzero : (∑ x, ((c.val x : ℝ) - (c'.val x : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, hsumc, hsumc', sub_self]
  have hsigned : (∑ x, (((c.val x - c'.val x : ℕ) : ℝ) - ((c'.val x - c.val x : ℕ) : ℝ)))
      = (∑ x, ((c.val x : ℝ) - (c'.val x : ℝ))) :=
    Finset.sum_congr rfl (fun x _ => (hcast x).symm)
  have hdiff : (∑ x, ((c.val x - c'.val x : ℕ) : ℝ))
      = ∑ x, ((c'.val x - c.val x : ℕ) : ℝ) := by
    have h := hsigned
    rw [Finset.sum_sub_distrib, hzero] at h
    exact sub_eq_zero.mp h
  have hlen : (∑ x, |(c.val x : ℝ) - (c'.val x : ℝ)|)
      = (∑ x, ((c.val x - c'.val x : ℕ) : ℝ))
        + ∑ x, ((c'.val x - c.val x : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => abs_natCast_sub _ _)
  have hsurplus : (countSurplus c c' : ℝ)
      = ∑ x, ((c.val x - c'.val x : ℕ) : ℝ) := by
    rw [countSurplus]
    exact Nat.cast_sum Finset.univ (fun x => c.val x - c'.val x)
  unfold countProfileHalfL1
  rw [hlen, hsurplus, hdiff]
  ring

omit [DecidableEq X] in
/-- Pointwise domination of total mass forces equality of two count vectors. -/
private theorem fun_eq_of_forall_le_of_sum_eq {f g : X → ℕ} (hle : ∀ x, f x ≤ g x)
    (hsum : ∑ x, f x = ∑ x, g x) : f = g := by
  funext x
  by_contra hne
  have hlt : f x < g x := lt_of_le_of_ne (hle x) hne
  have := Finset.sum_lt_sum (s := Finset.univ) (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
  omega

omit [DecidableEq X] in
/-- A count profile has zero surplus over another one exactly when they are
equal. -/
theorem countSurplus_eq_zero_iff (c c' : DatasetCountProfile X n) :
    countSurplus c c' = 0 ↔ c = c' := by
  constructor
  · intro h
    have hle : ∀ x, c.val x ≤ c'.val x := by
      intro x
      have hx : c.val x - c'.val x = 0 := by
        simpa using (Finset.sum_eq_zero_iff.mp h x (Finset.mem_univ x))
      exact Nat.le_of_sub_eq_zero hx
    have hsum : ∑ x, c.val x = ∑ x, c'.val x := by
      rw [countProfile_sum c, countProfile_sum c']
    exact Subtype.ext (fun_eq_of_forall_le_of_sum_eq hle hsum)
  · rintro rfl
    exact countSurplus_self c

omit [DecidableEq X] in
/-- A positive surplus produces a cell where the first profile is strictly
larger. -/
theorem exists_lt_of_countSurplus_pos (c c' : DatasetCountProfile X n)
    (h : 0 < countSurplus c c') : ∃ a, c'.val a < c.val a := by
  by_contra hcon
  push Not at hcon
  have : countSurplus c c' = 0 :=
    Finset.sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hcon x))
  omega

omit [DecidableEq X] in
/-- A positive surplus produces a cell where the second profile is strictly
larger, because the two profiles carry the same total mass. -/
theorem exists_gt_of_countSurplus_pos (c c' : DatasetCountProfile X n)
    (h : 0 < countSurplus c c') : ∃ b, c.val b < c'.val b := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ x, c'.val x = ∑ x, c.val x := by
    rw [countProfile_sum c', countProfile_sum c]
  have heq : c' = c := Subtype.ext (fun_eq_of_forall_le_of_sum_eq hcon hsum)
  subst heq
  simp at h

/-- One lattice transfer decreases the surplus over a fixed target profile by
exactly one: the source cell loses one record and the destination cell, which
was strictly below the target, stays below it. -/
theorem countSurplus_countShift_succ (c c' : DatasetCountProfile X n) {a b : X}
    (hab : a ≠ b) (ha : 0 < c.val a) (hca : c'.val a < c.val a)
    (hbc : c.val b < c'.val b) :
    countSurplus (countShift c a b hab ha) c' + 1 = countSurplus c c' := by
  set w := countShift c a b hab ha with hw
  have hbal : ∀ x, w.val x + (if x = a then 1 else 0) = c.val x + (if x = b then 1 else 0) :=
    fun x => countShift_balance c a b hab ha x
  have hwa : w.val a + 1 = c.val a := by
    have := hbal a
    simpa [hab] using this
  have hwb : w.val b = c.val b + 1 := by
    have := hbal b
    simpa [hab.symm] using this
  have hpoint : ∀ x, (w.val x - c'.val x) + (if x = a then 1 else 0) = c.val x - c'.val x := by
    intro x
    by_cases hx : x = a
    · have hwx : w.val x + 1 = c.val x := by rw [hx]; exact hwa
      have hcx : c'.val x < c.val x := by rw [hx]; exact hca
      simp only [ite_eq_left hx]
      omega
    · by_cases hxb : x = b
      · have hwbx : w.val x = c.val x + 1 := by rw [hxb]; exact hwb
        have hbcx : c.val x < c'.val x := by rw [hxb]; exact hbc
        simp only [ite_eq_right hx, Nat.add_zero]
        omega
      · have hwv : w.val x = c.val x := by
          have := hbal x
          simpa [hx, hxb] using this
        simp only [ite_eq_right hx, Nat.add_zero]
        rw [hwv]
  unfold countSurplus
  calc (∑ x, (w.val x - c'.val x)) + 1
      = (∑ x, ((w.val x - c'.val x) + (if x = a then 1 else 0))) := by
        rw [Finset.sum_add_distrib]
        simp
    _ = (∑ x, (c.val x - c'.val x)) :=
        Finset.sum_congr rfl (fun x _ => hpoint x)

/-- Every pair of attainable count profiles is joined by a chain of exactly
`countSurplus` single replacements. -/
theorem countProfileReach_countSurplus (c c' : DatasetCountProfile X n) :
    CountProfileReach c c' (countSurplus c c') := by
  suffices h : ∀ m, ∀ c c' : DatasetCountProfile X n, countSurplus c c' = m →
      CountProfileReach c c' m from h _ c c' rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro c c' hm
    by_cases hzero : countSurplus c c' = 0
    · have hcc : c = c' := (countSurplus_eq_zero_iff c c').mp hzero
      have hm0 : m = 0 := by rw [← hm]; exact hzero
      rw [hm0, ← hcc]
      exact CountProfileReach.refl c
    · have hpos : 0 < countSurplus c c' := Nat.pos_of_ne_zero hzero
      obtain ⟨a, ha⟩ := exists_lt_of_countSurplus_pos c c' hpos
      obtain ⟨b, hb⟩ := exists_gt_of_countSurplus_pos c c' hpos
      have hab : a ≠ b := by
        intro h; subst h; omega
      have hapos : 0 < c.val a := by omega
      have hdec := countSurplus_countShift_succ c c' hab hapos ha hb
      have hlt : countSurplus (countShift c a b hab hapos) c' < m := by
        rw [← hm]; omega
      have hrec := ih _ hlt (countShift c a b hab hapos) c' rfl
      have hfin : CountProfileReach c c'
          (countSurplus (countShift c a b hab hapos) c' + 1) :=
        CountProfileReach.step (countShift_adjacent c a b hab hapos) hrec
      rwa [hdec, hm] at hfin

/-- The half-`L¹` distance between two count profiles is an achievable, and
shortest, replacement count.  This is the general finite-alphabet form of
`eq:count-replacement-distance`. -/
theorem exists_countProfileReach_halfL1 (c c' : DatasetCountProfile X n) :
    ∃ r : ℕ, CountProfileReach c c' r ∧ (r : ℝ) = countProfileHalfL1 c c' :=
  ⟨countSurplus c c', countProfileReach_countSurplus c c',
    countSurplus_cast_eq_halfL1 c c'⟩

omit [DecidableEq X] in
/-- A count profile has zero distance to itself. -/
theorem countProfileHalfL1_self (c : DatasetCountProfile X n) : countProfileHalfL1 c c = 0 := by
  unfold countProfileHalfL1
  simp

/-- One lattice transfer changes the half-`L¹` distance to a fixed target
profile by exactly one, provided the source cell lies strictly above the target
and the destination cell strictly below it. -/
theorem countProfileHalfL1_countShift_add_one (c c' : DatasetCountProfile X n) {a b : X}
    (hab : a ≠ b) (ha : 0 < c.val a) (hca : c'.val a < c.val a)
    (hbc : c.val b < c'.val b) :
    countProfileHalfL1 (countShift c a b hab ha) c' + 1 = countProfileHalfL1 c c' := by
  have hdec := countSurplus_countShift_succ c c' hab ha hca hbc
  have hcast : ((countSurplus (countShift c a b hab ha) c' : ℝ) + 1)
      = (countSurplus c c' : ℝ) := by exact_mod_cast hdec
  have hleft := countSurplus_cast_eq_halfL1 (countShift c a b hab ha) c'
  have hright := countSurplus_cast_eq_halfL1 c c'
  linarith

/-- Any replacement chain is at least as long as the half-`L¹` distance. -/
theorem countProfileHalfL1_le_of_reach {c c' : DatasetCountProfile X n} {r : ℕ}
    (h : CountProfileReach c c' r) : countProfileHalfL1 c c' ≤ (r : ℝ) := by
  induction h with
  | refl c => simp [countProfileHalfL1_self c]
  | @step a b d r hcc htail ih =>
      calc countProfileHalfL1 a d
          ≤ countProfileHalfL1 a b + countProfileHalfL1 b d :=
            countProfileHalfL1_triangle a b d
        _ ≤ 1 + (r : ℝ) :=
            add_le_add (le_of_eq (countProfileHalfL1_eq_one_of_adjacent hcc)) ih
        _ = ((r + 1 : ℕ) : ℝ) := by push_cast; ring

omit [DecidableEq X] in
/-- Half-`L¹` distance is symmetric. -/
theorem countProfileHalfL1_comm (c c' : DatasetCountProfile X n) :
    countProfileHalfL1 c c' = countProfileHalfL1 c' c := by
  unfold countProfileHalfL1
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

/-! ### Centered mass vectors and the `E_k` norm

The manuscript sets `x_{n,a} = γ_n (a - n π₀)` and evaluates the defect on the
`E_k` norm, which on the centered subspace is half the `L¹` norm.  The next two
definitions make that identification explicit. -/

/-- Centered mass vector of a count profile: `a ↦ γ (a - n π)`. -/
def centeredCountVector (γ : ℝ) (π : X → ℝ) (c : DatasetCountProfile X n) : X → ℝ :=
  fun a => γ * ((c.val a : ℝ) - (n : ℝ) * π a)

/-- Half the `L¹` distance of two real vectors.  Documented reading, not a
formalized identification: applied to centered count vectors this is meant to
be the `E_k`-norm of `eq:count-replacement-distance`; see the module docstring
for why the `Papers`-layer `E_k` object is not imported here. -/
def halfL1 (u v : X → ℝ) : ℝ := (1 / 2) * ∑ a, |u a - v a|

omit [DecidableEq X] in
/-- The half-`L¹` distance of centered count vectors is the replacement count
times the lattice spacing: `halfL1 x_c x_{c'} = |γ| · r(c,c')`.  This is the
computation behind `eq:count-replacement-distance`; identifying the left-hand
`halfL1` with the `E_k`-norm itself is not formalized here (see the module
docstring). -/
theorem halfL1_centeredCountVector (γ : ℝ) (π : X → ℝ)
    (c c' : DatasetCountProfile X n) :
    halfL1 (centeredCountVector γ π c) (centeredCountVector γ π c') =
      |γ| * countProfileHalfL1 c c' := by
  have hterm : ∀ a : X,
      |centeredCountVector γ π c a - centeredCountVector γ π c' a| =
        |γ| * |(c.val a : ℝ) - (c'.val a : ℝ)| := by
    intro a
    have he : centeredCountVector γ π c a - centeredCountVector γ π c' a =
        γ * ((c.val a : ℝ) - (c'.val a : ℝ)) := by
      simp only [centeredCountVector]; ring
    rw [he, abs_mul]
  unfold halfL1 countProfileHalfL1
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
  ring

/-! ## B. Group privacy gives the channel TV modulus -/

/-- The transition-regime total-variation modulus
`Ω(d) = 1 ∧ (e^{2d} - 1 + d e^{2d})` of `eq:multinomial-channel-modulus`. -/
def countChannelModulus (d : ℝ) : ℝ :=
  min 1 (Real.exp (2 * d) - 1 + d * Real.exp (2 * d))

/-- The scaled chain length controls the scaled privacy budget: if
`ε ≤ 2γ` and `r γ = d` then `r ε ≤ 2d`. -/
theorem natCast_mul_le_two_mul {ε γ d : ℝ} {r : ℕ}
    (hεγ : ε ≤ 2 * γ) (hrγ : (r : ℝ) * γ = d) :
    (r : ℝ) * ε ≤ 2 * d := by
  calc (r : ℝ) * ε ≤ (r : ℝ) * (2 * γ) :=
        mul_le_mul_of_nonneg_left hεγ (Nat.cast_nonneg r)
    _ = 2 * d := by rw [← hrγ]; ring

/-- Exponential form of `natCast_mul_le_two_mul`. -/
theorem exp_natCast_mul_le_of_le_two {ε γ d : ℝ} {r : ℕ}
    (hεγ : ε ≤ 2 * γ) (hrγ : (r : ℝ) * γ = d) :
    Real.exp ((r : ℝ) * ε) ≤ Real.exp (2 * d) :=
  Real.exp_le_exp.mpr (natCast_mul_le_two_mul hεγ hrγ)

/-- The manuscript's defect estimate `D_n(r) ≤ δ_n r e^{r ε_n} ≤ d e^{2d}`
under the eventual conditions `ε ≤ 2γ`, `δ ≤ γ`, with `d = r γ`. -/
theorem approxDPDefect_geom_le {ε δ γ d : ℝ} {r : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hδγ : δ ≤ γ) (hεγ : ε ≤ 2 * γ) (hrγ : (r : ℝ) * γ = d) :
    δ * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)) ≤ d * Real.exp (2 * d) := by
  have hexp_le : ∀ j ∈ Finset.range r,
      Real.exp ((j : ℝ) * ε) ≤ Real.exp ((r : ℝ) * ε) := by
    intro j hj
    apply Real.exp_le_exp.mpr
    have hjle : (j : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
    exact mul_le_mul_of_nonneg_right hjle hε
  have hsum_le : (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))
      ≤ ∑ j ∈ Finset.range r, Real.exp ((r : ℝ) * ε) := Finset.sum_le_sum hexp_le
  have hconst : (∑ j ∈ Finset.range r, Real.exp ((r : ℝ) * ε))
      = (r : ℝ) * Real.exp ((r : ℝ) * ε) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_bound : (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))
      ≤ (r : ℝ) * Real.exp ((r : ℝ) * ε) := by rw [← hconst]; exact hsum_le
  have hexpr : (r : ℝ) * Real.exp ((r : ℝ) * ε) ≤ (r : ℝ) * Real.exp (2 * d) :=
    mul_le_mul_of_nonneg_left (exp_natCast_mul_le_of_le_two hεγ hrγ) (Nat.cast_nonneg r)
  calc δ * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))
      ≤ δ * ((r : ℝ) * Real.exp ((r : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left hsum_bound hδ
    _ ≤ γ * ((r : ℝ) * Real.exp ((r : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_right hδγ (mul_nonneg (Nat.cast_nonneg r) (Real.exp_pos _).le)
    _ ≤ γ * ((r : ℝ) * Real.exp (2 * d)) := mul_le_mul_of_nonneg_left hexpr hγ
    _ = d * Real.exp (2 * d) := by rw [← hrγ]; ring

/-- The scalar core of `eq:multinomial-channel-modulus`: two ordered event
inequalities with a chain factor `e^{rε}` and chain defect
`δ ∑_{j<r} e^{jε}` bound the total variation by `Ω(rγ)`.

This is the pure analytic step; the privacy chain hypotheses are supplied by
the caller (e.g. from `IsApproxDP.chain_bound_sum`). -/
theorem probabilityTV_le_of_chain_bounds
    {Z : Type*} [MeasurableSpace Z]
    (Q Q' : Measure Z) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {ε δ γ d : ℝ} {r : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hδγ : δ ≤ γ) (hεγ : ε ≤ 2 * γ) (hrγ : (r : ℝ) * γ = d)
    (hforward : ∀ A : Set Z, MeasurableSet A →
      Q A ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) * Q' A +
        ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)))
    (hbackward : ∀ A : Set Z, MeasurableSet A →
      Q' A ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) * Q A +
        ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))) :
    probabilityTV Q Q' ≤ ENNReal.ofReal (countChannelModulus d) := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε) :=
    Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
  have hfac1 : 1 ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg r) hε))
  have htv := probabilityTV_le_of_event_affine Q Q'
    (ENNReal.ofReal (Real.exp ((r : ℝ) * ε)))
    (ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)))
    hfac1 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hforward hbackward
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg hδ hsum_nn)] at htv
  have hkey : Real.exp ((r : ℝ) * ε) - 1
        + δ * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))
      ≤ Real.exp (2 * d) - 1 + d * Real.exp (2 * d) := by
    have h1 : Real.exp ((r : ℝ) * ε) - 1 ≤ Real.exp (2 * d) - 1 := by
      linarith [exp_natCast_mul_le_of_le_two hεγ hrγ]
    have h2 := approxDPDefect_geom_le hε hδ hγ hδγ hεγ hrγ
    linarith
  have hmain : probabilityTV Q Q'
      ≤ ENNReal.ofReal (Real.exp (2 * d) - 1 + d * Real.exp (2 * d)) :=
    htv.trans (ENNReal.ofReal_le_ofReal hkey)
  have hmin : ENNReal.ofReal (countChannelModulus d)
      = min (1 : ℝ≥0∞) (ENNReal.ofReal (Real.exp (2 * d) - 1 + d * Real.exp (2 * d))) := by
    rw [countChannelModulus, ENNReal.ofReal_min, ENNReal.ofReal_one]
  rw [hmin]
  exact le_min (probabilityTV_le_one Q Q') hmain

/-- `eq:multinomial-channel-modulus` for the symmetrized count readout channel:
if the mechanism is `(ε, δ)`-DP and, eventually, `ε ≤ 2γ` and `δ ≤ γ`, then
two count profiles whose centered mass vectors are `γ · (half-L¹)` apart have
readout laws at total variation distance at most `Ω(γ · halfL1)`.

Both ordered group-privacy inequalities are produced from the shortest
replacement chains supplied by `exists_countProfileReach_halfL1`. -/
theorem Mechanism.countReadoutChannel_probabilityTV_le_modulus
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ γ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hδγ : δ ≤ γ) (hεγ : ε ≤ 2 * γ) (c c' : DatasetCountProfile X n) :
    probabilityTV (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal (countChannelModulus (γ * countProfileHalfL1 c c')) := by
  obtain ⟨r, hpath, hr⟩ := exists_countProfileReach_halfL1 c c'
  obtain ⟨r', hpath', hr'⟩ := exists_countProfileReach_halfL1 c' c
  have hrr : r = r' := by
    have hcast : (r : ℝ) = (r' : ℝ) := by
      rw [hr, hr', countProfileHalfL1_comm]
    exact_mod_cast hcast
  subst hrr
  have hfac : approxDPFactor ε ^ r = ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) := by
    rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_pos ε).le, ← Real.exp_natCast_mul r ε]
  have hdef : approxDPDefect δ * approxDPGeom (approxDPFactor ε) r =
      ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)) := by
    rw [approxDPDefect, approxDPGeom_eq_sum, approxDPFactor]
    rw [show (∑ j ∈ Finset.range r, ENNReal.ofReal (Real.exp ε) ^ j) =
        ∑ j ∈ Finset.range r, ENNReal.ofReal ((Real.exp ε) ^ j) from
      Finset.sum_congr rfl (fun j _ => (ENNReal.ofReal_pow (Real.exp_pos ε).le j).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg (Real.exp_pos ε).le j),
      ← ENNReal.ofReal_mul hδ]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [← Real.exp_natCast_mul j ε])
  refine probabilityTV_le_of_chain_bounds (d := γ * countProfileHalfL1 c c') (r := r)
    (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c')
    hε hδ hγ hδγ hεγ ?_ ?_ ?_
  · rw [hr]; ring
  · intro A hA
    have h := M.countReadoutChannel_chain_bound f hf hM hε hδ hpath A hA
    rwa [hfac, hdef] at h
  · intro A hA
    have h := M.countReadoutChannel_chain_bound f hf hM hε hδ hpath' A hA
    rwa [hfac, hdef] at h

/-- The shortest replacement chain gives a globally linear TV bound in the
actual half-L¹ count distance. No strict positivity of either budget is needed. -/
theorem Mechanism.countReadoutChannel_probabilityTV_le_halfL1
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile X n) :
    probabilityTV (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal ((Real.exp ε - 1 + δ) * countProfileHalfL1 c c') := by
  have h := M.countReadoutChannel_probabilityTV_le_of_reach f hf hM hε hδ
    (countProfileReach_countSurplus c c')
  simpa only [countSurplus_cast_eq_halfL1, mul_comm] using h

/-! ## C. Transition-regime limits -/

/-- Under the transition scaling, the chain factor exponent converges:
`(r n) ε n → κ d` whenever `ε n / γ n → κ` and `(r n) γ n → d`. -/
theorem tendsto_natCast_mul_of_tendsto {ε γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hγ : ∀ n, γ n ≠ 0)
    (hκ : Tendsto (fun n => ε n / γ n) atTop (𝓝 κ))
    (hd : Tendsto (fun n => (r n : ℝ) * γ n) atTop (𝓝 d)) :
    Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d)) := by
  have hdecomp : ∀ n, (r n : ℝ) * ε n = ((r n : ℝ) * γ n) * (ε n / γ n) := by
    intro n
    field_simp [hγ n]
  simp only [hdecomp]
  simpa [mul_comm] using hd.mul hκ

/-- Geometric-sum identity behind the defect limit: for a positive step
`ε` and a nonzero lattice spacing `γ`,
`γ ∑_{j<r} e^{jε} = (e^{rε} - 1) / ((e^{ε} - 1)/γ)`. -/
private theorem mul_exp_sum_eq (hεpos : 0 < ε) (r : ℕ) :
    γ * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)) =
      (Real.exp ((r : ℝ) * ε) - 1) / ((Real.exp ε - 1) / γ) := by
  have hden : Real.exp ε - 1 ≠ 0 := by
    have hgt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hεpos
    linarith
  have hsum_eq : (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)) =
      ∑ j ∈ Finset.range r, Real.exp ε ^ j :=
    Finset.sum_congr rfl (fun j _ => Real.exp_natCast_mul j ε)
  have hpow : Real.exp ε ^ r = Real.exp ((r : ℝ) * ε) := (Real.exp_natCast_mul r ε).symm
  have hsum : (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)) =
      (Real.exp ((r : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
    rw [hsum_eq, eq_div_iff hden]
    rw [← hpow]
    exact geom_sum_mul (Real.exp ε) r
  rw [hsum, div_div_eq_mul_div]
  ring

/-- The manuscript scale identity `γ = e^{ε} - 1 + δ` (the definition of `γ_n`
in the transition regime, `eq:privacy-coordinates`) forces the additive share
of the budget: if `(e^{ε_n} - 1) / γ_n → κ` and `γ_n ≠ 0`, then
`δ_n / γ_n → 1 - κ`.

This is the project's `dpKappa + δ / dpGamma = 1`
(`Papers/PreciseEfficiency/Setup/DPScales.lean`) restated at the level of
the shared libraries, which may not import `Papers`; hence the scale identity
is taken as a hypothesis rather than derived from `dpGamma`. -/
theorem tendsto_delta_ratio_of_tendsto_kappa
    {ε δ γ : ℕ → ℝ} {κ : ℝ}
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ : ∀ n, γ n ≠ 0)
    (hκ : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) :
    Tendsto (fun n => δ n / γ n) atTop (𝓝 (1 - κ)) := by
  have hfun : (fun n => δ n / γ n) =
      fun n => 1 - (Real.exp (ε n) - 1) / γ n := by
    funext n
    have hden : Real.exp (ε n) - 1 + δ n ≠ 0 := by
      rw [← hscale n]; exact hγ n
    rw [hscale n]
    field_simp [hden]
    ring
  rw [hfun]
  exact tendsto_const_nhds.sub hκ

/-- Analytic core of the `eq:multinomial-group-privacy` limit: given the
additive-share limit `δ_n / γ_n → 1 - κ` and the scaled exponent limit
`(r n) ε n → κ d`, the chain defect converges to `Δ_κ(d)`. -/
private theorem tendsto_approxDPGeom_aux
    {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hκ : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (hc : Tendsto (fun n => δ n / γ n) atTop (𝓝 (1 - κ)))
    (hrε : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d))) :
    Tendsto (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 (dpProfileDelta κ d)) := by
  have hexp : Tendsto (fun n => Real.exp ((r n : ℝ) * ε n) - 1) atTop
      (𝓝 (Real.exp (κ * d) - 1)) :=
    ((Real.continuous_exp.tendsto (κ * d)).comp hrε).sub_const 1
  have hquot : Tendsto
      (fun n => (Real.exp ((r n : ℝ) * ε n) - 1) / ((Real.exp (ε n) - 1) / γ n))
      atTop (𝓝 ((Real.exp (κ * d) - 1) / κ)) :=
    hexp.div hκ (ne_of_gt hκpos)
  have hS : Tendsto (fun n => γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 (dpProfilePhi κ d)) := by
    have h := hquot
    simp only [← mul_exp_sum_eq (hεpos _)] at h
    rw [dpProfilePhi_eq_exp_sub_one_div hκpos]
    exact h
  have hD : Tendsto
      (fun n => (δ n / γ n) * (γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n)))
      atTop (𝓝 ((1 - κ) * dpProfilePhi κ d)) := hc.mul hS
  have htarget : (1 - κ) * dpProfilePhi κ d = dpProfileDelta κ d := by
    rw [dpProfileDelta]
  rw [htarget] at hD
  have hmul : (fun n => (δ n / γ n) *
        (γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))) =
      (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n)) := by
    funext n
    set S := ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n)
    field_simp [hγ n]
  rwa [hmul] at hD

/-- `eq:multinomial-group-privacy` limit identification: under
`eq:all-regime-limits` the chain defect converges to the profile defect `Δ_κ(d)`.

The hypotheses are the manuscript's own data: `hscale` is the definition of the
privacy coordinate `γ_n = e^{ε_n} - 1 + δ_n` (`eq:privacy-coordinates`), `hκ` is
the standing limit `κ_n = (e^{ε_n} - 1)/γ_n → κ ∈ [0,1]`
(`eq:all-regime-limits`), and `hrε` is supplied by
`tendsto_natCast_mul_of_tendsto` from `τ_n = n γ_n → τ` and `d = κ τ`.  The
additive share `δ_n/γ_n → 1 - κ` is *derived* from `hscale` and `hκ` by
`tendsto_delta_ratio_of_tendsto_kappa`, not assumed. -/
theorem tendsto_approxDPGeom_of_tendsto
    {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hκ : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (hrε : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d))) :
    Tendsto (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 (dpProfileDelta κ d)) :=
  tendsto_approxDPGeom_aux hεpos hγ hκ hκpos
    (tendsto_delta_ratio_of_tendsto_kappa hscale hγ hκ) hrε

/-- The additive-share form of `tendsto_approxDPGeom_of_tendsto`: a caller who
already has `δ_n / γ_n → 1 - κ` (without the scale identity) can use this
version directly. -/
theorem tendsto_approxDPGeom_of_tendsto_of_delta_ratio
    {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hκ : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (hc : Tendsto (fun n => δ n / γ n) atTop (𝓝 (1 - κ)))
    (hrε : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d))) :
    Tendsto (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 (dpProfileDelta κ d)) :=
  tendsto_approxDPGeom_aux hεpos hγ hκ hκpos hc hrε

/-- Compatibility of the limit profile with the `Ω(d)` channel modulus from
`eq:multinomial-channel-modulus`: on `0 ≤ κ ≤ 1` and `0 ≤ d` the profile defect
`Δ_κ(d) = (1 - κ) ∫_0^d e^{κ s} ds` is at most `d e^{2d}`, the linear-in-`d`
part of `countChannelModulus`.  This is the check that identifying the
chain-defect limit with `Δ_κ(d)` sits inside the same `O(d)` scale as the
finite-`n` total-variation bound; `κ = 1` degenerates to `Δ_1(d) = 0`
(`dpProfileDelta_one`). -/
theorem dpProfileDelta_le_mul_exp {κ d : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    dpProfileDelta κ d ≤ d * Real.exp (2 * d) := by
  have hphi : dpProfilePhi κ d ≤ d * Real.exp (2 * d) := by
    have hlin : dpProfilePhi κ d ≤ d * Real.exp (κ * (2 * d)) :=
      dpProfilePhi_le_linear hκ0 (by linarith) hd (by linarith)
    have hexp : Real.exp (κ * (2 * d)) ≤ Real.exp (2 * d) :=
      Real.exp_le_exp.mpr
        (calc κ * (2 * d) ≤ 1 * (2 * d) := mul_le_mul_of_nonneg_right hκ1 (by linarith)
          _ = 2 * d := one_mul _)
    exact hlin.trans (mul_le_mul_of_nonneg_left hexp hd)
  have hphi0 : 0 ≤ dpProfilePhi κ d := dpProfilePhi_nonneg hκ0 hd
  have hcoef : 1 - κ ≤ 1 := by linarith
  calc dpProfileDelta κ d = (1 - κ) * dpProfilePhi κ d := rfl
    _ ≤ 1 * dpProfilePhi κ d := mul_le_mul_of_nonneg_right hcoef hphi0
    _ ≤ 1 * (d * Real.exp (2 * d)) := mul_le_mul_of_nonneg_left hphi zero_le_one
    _ = d * Real.exp (2 * d) := one_mul _

end FormalDP
end
