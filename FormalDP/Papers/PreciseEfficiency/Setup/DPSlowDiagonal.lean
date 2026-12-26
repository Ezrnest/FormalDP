import FormalDP.Analysis.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Papers / PreciseEfficiency / Setup / DPSlowDiagonal

Slow double diagonals for the ambient privacy-attainment proof
(`eq:ambient-slow-diagonal`).

The manuscript needs two index sequences `mₙ → ∞`, `Rₙ → ∞` on a common slow
diagonal such that

* `Rₙ / τₙ → 0`,
* `Rₙ³ a_{mₙ} → 0`,
* `Rₙ³ ω(C₀ Rₙ/τₙ) → 0`,
* `Rₙ² √(d_{mₙ} n γₙ²) → 0`,
* `Rₙ² n γₙ² → 0`.

The point is that the requirements only *upper*-bound the growth of `Rₙ` (they
say "large, but not too fast"), while `m` must simultaneously be large enough to
make `a_m` small and small enough to keep `d_m` controlled.  The construction
below is a single diagonal over the level `j`: at level `j` the pair
`(R, m) = (j, m_j)` is admissible as soon as `n` is large, and the level itself
is chosen by `exists_eventual_diagonal`.

The diagonal-selection lemmas already in `FormalDP.Analysis.Asymptotics`
(`exists_eventual_diagonal`, `exists_diagonal_limsup_le`,
`exists_expanding_shrinking_radii`) are single-parameter; the two-parameter
version needed here is `exists_slowRadius_index_diagonal`.
-/

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-! ### Composing a one-sided limit with a nonnegative vanishing sequence -/

/-- If `ω → 0` along `𝓝[>] 0` and `ω 0 = 0`, then `ω (u n) → 0` for every
nonnegative sequence `u n → 0`.  The value `ω 0 = 0` is what covers the
degenerate case `u n = 0`; without it `ω` may jump at `0` even though it
vanishes along the right half-neighborhood. -/
private theorem tendsto_omega_comp_of_nonneg {ω : ℝ → ℝ} (hω0 : ω 0 = 0)
    (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 ≤ u n) :
    Tendsto (fun n => ω (u n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδsub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hω (Metric.ball_mem_nhds (0 : ℝ) hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hpos
  refine ⟨max N M, fun n hn => ?_⟩
  have hball : u n ∈ Metric.ball (0 : ℝ) δ := hN n (le_trans (le_max_left N M) hn)
  have hpn : 0 ≤ u n := hM n (le_trans (le_max_right N M) hn)
  rcases eq_or_lt_of_le hpn with h | h
  · rw [← h, hω0]; simpa using hε
  · exact hδsub ⟨hball, h⟩

/-! ### Q1: the radius sequence alone -/

/-- **Radius part of the slow diagonal.**

Given `τₙ → ∞`, `n γₙ² → 0`, a nonnegative modulus `ω` vanishing at `0` from the
right with `ω 0 = 0`, and `C₀ ≥ 0`, there is `Rₙ → ∞` growing slowly enough that

`Rₙ/τₙ → 0`, `Rₙ² n γₙ² → 0` and `Rₙ³ ω(C₀ Rₙ/τₙ) → 0`.

The proof diagonalizes over integer levels: level `j` is admissible at time `n`
once `j/τₙ`, `j² n γₙ²` and `j³ ω(C₀ j/τₙ)` are all below `1/(j+1)`, which holds
eventually for each fixed `j` because `τₙ → ∞`, `n γₙ² → 0`, and
`ω(C₀ j/τₙ) → 0`.  Picking the largest admissible level yields the claim.

The hypothesis `ω 0 = 0` is only needed for the degenerate case `C₀ = 0`, where
the argument `C₀ Rₙ/τₙ` is identically `0` and no one-sided neighborhood of `0`
is entered.  The hypothesis `ω ≥ 0` supplies the `0 ≤ ·` half of the squeeze; it
could be dropped by squeezing `|ω|` instead, but the manuscript's modulus is a
total-variation modulus and hence nonnegative. -/
theorem exists_slowRadius (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (γ : ℕ → ℝ) (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 0))
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)) (hω0 : ω 0 = 0)
    (hωnn : ∀ u, 0 ≤ ω u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0) := by
  classical
  let Q : ℕ → ℕ → Prop := fun j n =>
    (j : ℝ) / τ n ≤ 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) ^ 2 * ((n : ℝ) * γ n ^ 2) ≤ 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n) ≤ 1 / ((j : ℝ) + 1)
  have hQ : ∀ j, ∀ᶠ n in atTop, Q j n := by
    intro j
    have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ∀ᶠ n : ℕ in atTop, (j : ℝ) / τ n ≤ 1 / ((j : ℝ) + 1) := by
      filter_upwards [hτ.eventually_ge_atTop ((j : ℝ) * ((j : ℝ) + 1) + 1)] with n hn
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hpos : 0 < τ n := by
        nlinarith [mul_nonneg hj0 (show (0 : ℝ) ≤ (j : ℝ) + 1 by linarith)]
      rw [div_le_div_iff₀ hpos hjp]
      linarith
    have h2 : ∀ᶠ n : ℕ in atTop,
        (j : ℝ) ^ 2 * ((n : ℝ) * γ n ^ 2) ≤ 1 / ((j : ℝ) + 1) := by
      have hc : Tendsto (fun n : ℕ => (j : ℝ) ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0) := by
        simpa using hγ.const_mul ((j : ℝ) ^ 2)
      exact (hc.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono fun _ hn => hn.le
    have h3 : ∀ᶠ n : ℕ in atTop,
        (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n) ≤ 1 / ((j : ℝ) + 1) := by
      have hcomp : Tendsto (fun n : ℕ => ω (C₀ * (j : ℝ) / τ n)) atTop (𝓝 0) := by
        refine tendsto_omega_comp_of_nonneg hω0 hω ?_ ?_
        · simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp hτ).const_mul (C₀ * (j : ℝ))
        · filter_upwards [hτ.eventually_gt_atTop 0] with n hn
          exact div_nonneg (mul_nonneg hC₀ (Nat.cast_nonneg j)) hn.le
      have hc : Tendsto (fun n : ℕ => (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n)) atTop (𝓝 0) := by
        simpa using hcomp.const_mul ((j : ℝ) ^ 3)
      exact (hc.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono fun _ hn => hn.le
    filter_upwards [h1, h2, h3] with n h1n h2n h3n
    exact ⟨h1n, h2n, h3n⟩
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal Q hQ
  let R : ℕ → ℝ := fun n => (k n : ℝ)
  have hRtend : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hinv : Tendsto (fun n => 1 / (R n + 1)) atTop (𝓝 0) := by
    simpa [R, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually_gt_atTop 0
  refine ⟨R, hRtend, ?_, ?_, ?_⟩
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.1) hinv
    filter_upwards [hτpos] with n hn
    exact div_nonneg (by positivity) hn.le
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.2.1) hinv
    exact Eventually.of_forall fun n =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.2.2) hinv
    exact Eventually.of_forall fun n => mul_nonneg (by positivity) (hωnn _)

/-! ### Q3: the two-parameter diagonal -/

/-- Select a nonnegative histogram radius and partition index while also
meeting any condition eventually valid at each fixed integer radius. This
permits target remainders and domain constraints on the same diagonal. -/
theorem exists_slowRadius_index_diagonal_with_conditions
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (d : ℕ → ℕ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (γ : ℕ → ℝ) (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 0))
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)) (hω0 : ω 0 = 0)
    (hωnn : ∀ u, 0 ≤ ω u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (condition : ℝ → ℕ → Prop)
    (hcondition : ∀ j : ℕ, ∀ᶠ n in atTop, condition (j : ℝ) n) :
    ∃ (R : ℕ → ℝ) (m : ℕ → ℕ), (∀ n, 0 ≤ R n) ∧
      (∀ᶠ n in atTop, condition (R n) n) ∧ Tendsto R atTop atTop ∧ Tendsto m atTop atTop ∧
        Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
          atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0) := by
  classical
  let b : ℕ → ℝ := fun n => (n : ℝ) * γ n ^ 2
  have hb : Tendsto b atTop (𝓝 0) := hγ
  let Q : ℕ → ℕ → Prop := fun j n =>
    (j : ℝ) / τ n ≤ 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) ^ 2 * b n ≤ 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n) ≤ 1 / ((j : ℝ) + 1) ∧
      ∃ m ≥ j, (j : ℝ) ^ 3 * |a m| ≤ 1 / ((j : ℝ) + 1) ∧
        (j : ℝ) ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / ((j : ℝ) + 1)
  have hQ : ∀ j, ∀ᶠ n in atTop, Q j n := by
    intro j
    have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ∀ᶠ n : ℕ in atTop, (j : ℝ) / τ n ≤ 1 / ((j : ℝ) + 1) := by
      filter_upwards [hτ.eventually_ge_atTop ((j : ℝ) * ((j : ℝ) + 1) + 1)] with n hn
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hpos : 0 < τ n := by
        nlinarith [mul_nonneg hj0 (show (0 : ℝ) ≤ (j : ℝ) + 1 by linarith)]
      rw [div_le_div_iff₀ hpos hjp]
      linarith
    have h2 : ∀ᶠ n : ℕ in atTop, (j : ℝ) ^ 2 * b n ≤ 1 / ((j : ℝ) + 1) := by
      have hc : Tendsto (fun n : ℕ => (j : ℝ) ^ 2 * b n) atTop (𝓝 0) := by
        simpa using hb.const_mul ((j : ℝ) ^ 2)
      exact (hc.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono fun _ hn => hn.le
    have h3 : ∀ᶠ n : ℕ in atTop,
        (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n) ≤ 1 / ((j : ℝ) + 1) := by
      have hcomp : Tendsto (fun n : ℕ => ω (C₀ * (j : ℝ) / τ n)) atTop (𝓝 0) := by
        refine tendsto_omega_comp_of_nonneg hω0 hω ?_ ?_
        · simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp hτ).const_mul (C₀ * (j : ℝ))
        · filter_upwards [hτ.eventually_gt_atTop 0] with n hn
          exact div_nonneg (mul_nonneg hC₀ (Nat.cast_nonneg j)) hn.le
      have hc : Tendsto (fun n : ℕ => (j : ℝ) ^ 3 * ω (C₀ * (j : ℝ) / τ n)) atTop (𝓝 0) := by
        simpa using hcomp.const_mul ((j : ℝ) ^ 3)
      exact (hc.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono fun _ hn => hn.le
    have h4 : ∀ᶠ n : ℕ in atTop,
        ∃ m ≥ j, (j : ℝ) ^ 3 * |a m| ≤ 1 / ((j : ℝ) + 1) ∧
          (j : ℝ) ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / ((j : ℝ) + 1) := by
      have habs : Tendsto (fun m : ℕ => (j : ℝ) ^ 3 * |a m|) atTop (𝓝 0) := by
        simpa using ha.abs.const_mul ((j : ℝ) ^ 3)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((habs.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono fun _ hn => hn.le)
      obtain ⟨m₀, hm₀j, hm₀a⟩ :
          ∃ m₀ : ℕ, j ≤ m₀ ∧ (j : ℝ) ^ 3 * |a m₀| ≤ 1 / ((j : ℝ) + 1) :=
        ⟨max N j, le_max_right N j, hN (max N j) (le_max_left N j)⟩
      have hs : Tendsto (fun n : ℕ => Real.sqrt ((d m₀ : ℝ) * b n)) atTop (𝓝 0) := by
        have hdb : Tendsto (fun n : ℕ => (d m₀ : ℝ) * b n) atTop (𝓝 0) := by
          simpa using hb.const_mul (d m₀ : ℝ)
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hdb
      have hsq : Tendsto (fun n : ℕ => (j : ℝ) ^ 2 * Real.sqrt ((d m₀ : ℝ) * b n))
          atTop (𝓝 0) := by
        simpa using hs.const_mul ((j : ℝ) ^ 2)
      exact (hsq.eventually (Iio_mem_nhds (one_div_pos.mpr hjp))).mono
        fun n hn => ⟨m₀, hm₀j, hm₀a, hn.le⟩
    filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
    exact ⟨h1n, h2n, h3n, h4n⟩
  obtain ⟨k, hk, hboth⟩ := exists_eventual_diagonal
    (fun j n => Q j n ∧ condition (j : ℝ) n) (fun j => (hQ j).and (hcondition j))
  have hdiag : ∀ᶠ n in atTop, Q (k n) n := hboth.mono fun n hn => hn.1
  let R : ℕ → ℝ := fun n => (k n : ℝ)
  let P : ℕ → ℕ → Prop := fun n m => k n ≤ m ∧
    (k n : ℝ) ^ 3 * |a m| ≤ 1 / ((k n : ℝ) + 1) ∧
    (k n : ℝ) ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / ((k n : ℝ) + 1)
  have hP : ∀ᶠ n in atTop, ∃ m, P n m := hdiag.mono fun n hn => hn.2.2.2
  let m : ℕ → ℕ := fun n => if h : ∃ m', P n m' then h.choose else 0
  have hm : ∀ᶠ n in atTop, P n (m n) := by
    filter_upwards [hP] with n hn
    have heq : m n = hn.choose := by
      simp only [m]
      exact dite_eq_left hn
    rw [heq]
    exact hn.choose_spec
  have hRtend : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hmtend : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [hk.eventually_ge_atTop c, hm.mono fun n hn => hn.1] with n h1 h2
    exact le_trans h1 h2
  have hinv : Tendsto (fun n => 1 / (R n + 1)) atTop (𝓝 0) := by
    simpa [R, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually_gt_atTop 0
  refine ⟨R, m, (fun n => Nat.cast_nonneg _), hboth.mono (fun n hn => hn.2),
    hRtend, hmtend, ?_, ?_, ?_, ?_, ?_⟩
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.1) hinv
    filter_upwards [hτpos] with n hn
    exact div_nonneg (by positivity) hn.le
  · have habs : Tendsto (fun n => |R n ^ 3 * a (m n)|) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hinv
      filter_upwards [hm] with n hn
      calc |R n ^ 3 * a (m n)| = R n ^ 3 * |a (m n)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R n ^ 3)]
        _ ≤ 1 / (R n + 1) := hn.2.1
    exact (tendsto_zero_iff_abs_tendsto_zero (fun n => R n ^ 3 * a (m n))).mpr
      (by simpa [Function.comp_def] using habs)
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.2.2.1) hinv
    exact Eventually.of_forall fun n => mul_nonneg (by positivity) (hωnn _)
  · apply squeeze_zero' _ (hm.mono fun n hn => hn.2.2) hinv
    exact Eventually.of_forall fun n => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · apply squeeze_zero' _ (hdiag.mono fun n hn => hn.2.1) hinv
    exact Eventually.of_forall fun n =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))



/-- **Slow two-parameter diagonal (`eq:ambient-slow-diagonal`).**

Given `a_m → 0`, an arbitrary `d : ℕ → ℕ` with finite values, `τₙ → ∞`,
`n γₙ² → 0`, and a nonnegative modulus `ω` with `ω 0 = 0` vanishing at `0` from
the right, there are `Rₙ → ∞` and `mₙ → ∞` with

* `Rₙ/τₙ → 0`,
* `Rₙ³ a_{mₙ} → 0`,
* `Rₙ³ ω(C₀ Rₙ/τₙ) → 0`,
* `Rₙ² √(d_{mₙ} · n γₙ²) → 0`,
* `Rₙ² n γₙ² → 0`.

**Why the two sequences cannot be chosen one after the other.**  Choosing `R`
first and only then `m` is *false* in general: with `Rₙ = n`, `a_m = 1/(m+1)`,
`d_m = m+1`, `γₙ = 1/(n+1)` one has `n γₙ² ≤ 1/(n+1) → 0`, while
`Rₙ² √(d_{mₙ} n γₙ²) ≥ n²√(n/(n+1)²) → ∞` for *every* sequence `mₙ`, so no
choice of `m` can repair a badly chosen `R`.  The two indices must be produced
together: this is what the diagonal below does.  (The other direction is fine —
`exists_slowRadius` is the radius part alone, and the manuscript's own use of
the diagonal is exactly the joint statement.)

The proof runs a single diagonal on the level `j`, simultaneously requiring

* `j/τₙ ≤ 1/(j+1)`, `j² n γₙ² ≤ 1/(j+1)`, `j³ ω(C₀ j/τₙ) ≤ 1/(j+1)` (radius
  conditions at radius `j`), and
* the *existence* of an index `m ≥ j` with `j³ |a_m| ≤ 1/(j+1)` and
  `j² √(d_m n γₙ²) ≤ 1/(j+1)`.

For each fixed `j` both halves hold for all large `n`: the first because
`τₙ → ∞`, `n γₙ² → 0` and `ω(C₀ j/τₙ) → 0`; the second by first taking `m ≥ j`
with `|a_m|` small (independent of `n`) and then using `n γₙ² → 0` for that
fixed `m`.  `exists_eventual_diagonal` then selects the largest admissible level
`kₙ`, `R := kₙ`, and `mₙ` is read off from the existential witness.  No growth
hypothesis on `d` is used: for each level `j` the witness `m` is a `j`-dependent
constant, and only finiteness of `d` at that single index enters. -/
theorem exists_slowRadius_index_diagonal
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (d : ℕ → ℕ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (γ : ℕ → ℝ) (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 0))
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)) (hω0 : ω 0 = 0)
    (hωnn : ∀ u, 0 ≤ ω u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ (R : ℕ → ℝ) (m : ℕ → ℕ),
      Tendsto R atTop atTop ∧ Tendsto m atTop atTop ∧
        Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
          atTop (𝓝 0) ∧
        Tendsto (fun n => R n ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0)  := by
  obtain ⟨R, m, _, _, hR, hm, hRτ, hRa, hRω, hRd, hRγ⟩ :=
    exists_slowRadius_index_diagonal_with_conditions a ha d τ hτ γ hγ ω
      hω hω0 hωnn hC₀ (fun _ _ => True) (fun _ => Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨R, m, hR, hm, hRτ, hRa, hRω, hRd, hRγ⟩

/-! ### Q2, corrected: the index sequence from a receding window -/

/-- **Extracting the index sequence from a receding window.**

The literal "first fix `R`, then find `m`" statement is *false* (see the
counterexample in `exists_slowRadius_index_diagonal`).  What is true, and is the
diagonal step used by the manuscript, is the following: if the admissible window

`{m | Rₙ³ |a_m| ≤ 1/(Rₙ+1) and Rₙ² √(d_m · bₙ) ≤ 1/(Rₙ+1)}`

is eventually nonempty *above every level* `c`, then a single sequence `mₙ → ∞`
satisfies both conclusions.

The level-wise hypothesis is exactly the missing ingredient of the literal
statement: it says the window recedes to infinity, which fails as soon as `R`
grows too fast relative to the decay of `a` and `d`.  Here it is supplied as a
hypothesis because it is a property of the triple `(a, d, R)`, not of the
extraction; `exists_slowRadius_index_diagonal` discharges it by constructing `R`
and the witness level simultaneously. -/
theorem exists_slowIndex_of_eventual_window
    (a : ℕ → ℝ) (d : ℕ → ℕ) (b : ℕ → ℝ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hwin : ∀ c : ℕ, ∀ᶠ n in atTop, ∃ m ≥ c,
      R n ^ 3 * |a m| ≤ 1 / (R n + 1) ∧
        R n ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / (R n + 1)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * b n)) atTop (𝓝 0) := by
  classical
  let Q : ℕ → ℕ → Prop := fun c n => ∃ m ≥ c,
    R n ^ 3 * |a m| ≤ 1 / (R n + 1) ∧
      R n ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / (R n + 1)
  have hQ : ∀ c, ∀ᶠ n in atTop, Q c n := fun c => hwin c
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal Q hQ
  let P : ℕ → ℕ → Prop := fun n m => k n ≤ m ∧
    R n ^ 3 * |a m| ≤ 1 / (R n + 1) ∧
    R n ^ 2 * Real.sqrt ((d m : ℝ) * b n) ≤ 1 / (R n + 1)
  have hP : ∀ᶠ n in atTop, ∃ m, P n m := hdiag.mono fun n hn => hn
  let m : ℕ → ℕ := fun n => if h : ∃ m', P n m' then h.choose else 0
  have hm : ∀ᶠ n in atTop, P n (m n) := by
    filter_upwards [hP] with n hn
    have heq : m n = hn.choose := by
      simp only [m]
      exact dite_eq_left hn
    rw [heq]
    exact hn.choose_spec
  have hmtend : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [hk.eventually_ge_atTop c, hm.mono fun n hn => hn.1] with n h1 h2
    exact le_trans h1 h2
  have hinv : Tendsto (fun n => 1 / (R n + 1)) atTop (𝓝 0) := by
    have hR1 : Tendsto (fun n => R n + 1) atTop atTop := hR.atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hR1
  have hRpos : ∀ᶠ n in atTop, (0 : ℝ) < R n := hR.eventually_gt_atTop 0
  refine ⟨m, hmtend, ?_, ?_⟩
  · have habs : Tendsto (fun n => |R n ^ 3 * a (m n)|) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hinv
      filter_upwards [hm, hRpos] with n hn hRn
      calc |R n ^ 3 * a (m n)| = R n ^ 3 * |a (m n)| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hRn.le 3)]
        _ ≤ 1 / (R n + 1) := hn.2.1
    exact (tendsto_zero_iff_abs_tendsto_zero (fun n => R n ^ 3 * a (m n))).mpr
      (by simpa [Function.comp_def] using habs)
  · apply squeeze_zero'
      (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (hm.mono fun n hn => hn.2.2) hinv

end FormalDP
