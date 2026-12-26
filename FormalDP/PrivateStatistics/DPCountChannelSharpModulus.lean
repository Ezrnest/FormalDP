import FormalDP.PrivateStatistics.DPCountLatticeModulus
import FormalDP.PrivateStatistics.CompactProfileSelection
import FormalDP.PrivateStatistics.DPCountReadout

/-!
# The sharp count-channel modulus `ω_κ` from the raw chain coefficients

`DPCountLatticeModulus.lean` bounds the count-readout channel by the *relaxed*
transition-regime modulus

`countChannelModulus d = 1 ∧ (e^{2d} - 1 + d e^{2d})`,

obtained from the ordered group-privacy chain after replacing the raw chain
factor `e^{rε}` by `e^{2d}` and the raw chain defect `δ ∑_{j<r} e^{jε}` by
`d e^{2d}` (`eq:multinomial-channel-modulus`, the step-2b estimate of
`lem:finite-window-count-transfer`).

That relaxation destroys exactly the information the DP-efficiency limit needs:
the relaxed modulus stays at the `O(d)` scale of `d e^{2d}`, while the *raw*
count-channel bound converges to the capped profile modulus

`ω_κ(d) = dpProfileOmega κ d = 1 ∧ φ_κ(d)`,  `φ_κ(d) = ∫_0^d e^{κ s} ds`,

which is the quantity the dense-kernel compactness theorem
`exists_common_profile_subseq_dense_kernel_of_approximating_family` consumes.
This file supplies the sharp modulus and the assembly that feeds that theorem.

## Main declarations

* `FormalDP.probabilityTV_le_of_chain_bounds_sharp` — the sharp scalar step: the raw
  two-sided chain inequality bounds event-TV by `1 ∧ (e^{rε} - 1 + δ ∑_{j<r} e^{jε})`,
  without relaxing to `2d`.
* `FormalDP.Mechanism.countReadoutChannel_probabilityTV_le_sharp` — the sharp
  companion of `Mechanism.countReadoutChannel_probabilityTV_le_modulus` at the
  shortest replacement count `countSurplus c c'`.
* `FormalDP.tendsto_approxDPFactor_pow`, `FormalDP.tendsto_approxDPDefect_geom` — the
  two coefficient limits, in the `ℝ≥0∞` form required by
  `exists_common_profile_subseq_of_eventually_affine`.
* `FormalDP.limsup_probabilityTV_countReadoutChannel_le_profileOmega` and its
  `_of_tendsto` form — the `hTV` producer, with `ω_κ` on the right-hand side.
* `FormalDP.Mechanism.countReadoutChannel_event_le_of_chain`,
  `FormalDP.countReadoutChannel_coefficients_tendsto` — the `hineq` and `hc`/`hb`
  producers.
* `FormalDP.exists_common_profile_subseq_dense_kernel_of_countReadoutChannel` — the
  full assembly.
* `FormalDP.tendsto_delta_mul_sum_exp_of_exp_ratio_zero`, with the two elementary
  supporting lemmas `FormalDP.exp_sub_one_mul_sum_exp` and
  `FormalDP.tendsto_mul_sum_exp_of_mul_tendsto` — the `κ = 0` endpoint, obtained
  without dividing by `κ` (section G).
* `FormalDP.tendsto_approxDPDefect_geom_kappa_zero`,
  `FormalDP.countReadoutChannel_coefficients_tendsto_kappa_zero`,
  `FormalDP.limsup_probabilityTV_countReadoutChannel_le_profileOmega_of_tendsto_kappa_zero`
  and `FormalDP.exists_common_profile_subseq_dense_kernel_of_countReadoutChannel_kappa_zero`
  — the `κ = 0` companions of the corresponding declarations above.

## The two profile identities

The bridge from the raw coefficients to `ω_κ` is the pair of identifications

* `profileFactor κ d = ENNReal.ofReal (Real.exp (κ * d))` and
  `profileDefect κ d = ENNReal.ofReal (dpProfileDelta κ d)` — both `rfl`
  (`FormalDP.profileFactor_eq_ofReal_exp`, `FormalDP.profileDefect_eq_ofReal_dpProfileDelta`), so the
  `κ`-profile factor *is* `e^{κd}` and the profile defect *is* `Δ_κ(d)`;
* `Real.exp (κ * d) - 1 + dpProfileDelta κ d = dpProfilePhi κ d` for
  `0 ≤ κ ≤ 1`, `0 ≤ d`, which is the project's existing
  `FormalDP.dpProfile_factor_sub_one_add_delta` (`Privacy/DPProfile.lean`); the
  `ℝ≥0∞`-shaped corollary
  `FormalDP.ofReal_toReal_profileFactor_sub_one_add_profileDefect` below is the form
  used here.  (It is reused, not reproved: the identity is already in the privacy
  layer, and its endpoint cases are already handled by `dpProfilePhi_kappa_zero`
  (`φ_0(d) = d`) and `dpProfilePhi_one` (`φ_1(d) = e^d - 1`, with `Δ_1(d) = 0`).)

Consequently the raw finite-`n` coefficients converge to the profile factor
`e^{κd}` and the profile defect `Δ_κ(d)`, and the limiting law satisfies the
`κ`-profile event inequality
`K x A ≤ profileFactor κ d * K y A + profileDefect κ d` along every ordered
pair, whence `ω_κ` by `ProfileKernel.probabilityTV_le_profileOmega`.

## What this file replaces

This is the general finite-alphabet replacement for the `Bool`-only chain of
`PrivateStatistics/DPConditionalCount.lean`: the finite-`n` step replaces
`Mechanism.countReadoutChannel_probabilityTV_toReal_le_scaled_distance`
(which routes through `dpBernoulliScaledCount_distance_eq_gamma_mul_natAbs`),
and the limiting modulus replaces the `Ω(d) = d`-scale bound used inside
`exists_common_conditional_count_profile_subseq_dense_kernel`.  At the level of
the transition-regime limit it is the *sharp companion* of
`limsup_probabilityTV_countReadout_le_modulus` in the `Papers` layer
(`Setup/DPCountChannelLattice.lean`), with the same left-hand side,
but `ω_κ` instead of `Ω` on the right.

## Named hypotheses and their manuscript reading

* `hε : ∀ n, 0 ≤ ε n` and `hδ : ∀ n, 0 ≤ δ n` — the privacy budgets of
  `eq:privacy-coordinates`.
* `hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n` — the definition of the
  privacy coordinate `γ_n = e^{ε_n} - 1 + δ_n`.
* `hκlim : (e^{ε n} - 1) / γ n → κ` — the standing limit `κ_n → κ ∈ [0,1]` of
  `eq:all-regime-limits`.
* `hγ0 : γ n → 0` — likewise from `eq:all-regime-limits`; used only to derive
  the vanishing budgets `ε n → 0`.
* `hεpos : ∀ n, 0 < ε n` — nondegenerate budgets.  Needed because
  `tendsto_approxDPGeom_of_tendsto` divides by `κ`, and because the elementary
  ratio limit `ε/(e^ε - 1) → 1` genuinely fails when `ε n = 0` infinitely often
  (`0 / (e^0 - 1) = 0` along that subsequence).
* `hdist : (countSurplus (C x n) (C y n) : ℝ) * γ n → dlim x y` — the
  count-lattice normalisation `d = γ_n r_n` of `eq:count-replacement-distance`.
  It is *not* automatic: in the `Papers` layer it is discharged from
  `countChannelLatticePoint_dist` together with the convergence of the lattice
  shadow (`tendsto_countChannelShadow`), and it is exactly there that the
  hypotheses `γ n → 0`, `n γ n → ∞` and `π₀ > 0` are consumed.

## The `κ = 0` endpoint

`tendsto_approxDPGeom_of_tendsto` requires `0 < κ` (it divides by `κ`), so the
`_of_tendsto` forms are stated for `0 < κ ≤ 1`.  That endpoint is *not* weakened
or silently dropped: the general form
`limsup_probabilityTV_countReadoutChannel_le_profileOmega` takes the two
coefficient limits as explicit hypotheses, and section G supplies them at
`κ = 0` directly — from `(e^{ε n} - 1)/γ n → 0` to
`δ n * ∑_{j < r n} e^{j ε n} → Δ_0(d) = φ_0(d) = d` — by an algebraic split of
the defect along `hscale` plus the finite geometric identity, never dividing
by `κ`.  The `_of_tendsto` forms are therefore available over the whole regime
`κ ∈ [0,1]`: `0 < κ ≤ 1` above, `κ = 0` in the `_kappa_zero` companions.
(`tendsto_approxDPGeom_of_tendsto` itself is left untouched.)
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

/-! ## A. The sharp scalar modulus from the raw chain coefficients -/

/-- Sharp companion of `FormalDP.probabilityTV_le_of_chain_bounds`: the *raw*
two-sided chain inequality with factor `e^{rε}` and defect `δ ∑_{j<r} e^{jε}`
bounds event-TV by the capped raw modulus `1 ∧ (e^{rε} - 1 + δ ∑_{j<r} e^{jε})`.

No relaxation `e^{rε} ≤ e^{2d}`, `δ ∑_{j<r} e^{jε} ≤ d e^{2d}` is performed, so
the bound converges to `ω_κ` rather than staying at the `d e^{2d}` scale. -/
theorem probabilityTV_le_of_chain_bounds_sharp
    {Z : Type*} [MeasurableSpace Z]
    (Q Q' : Measure Z) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {ε δ : ℝ} {r : ℕ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hforward : ∀ A : Set Z, MeasurableSet A →
      Q A ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) * Q' A +
        ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)))
    (hbackward : ∀ A : Set Z, MeasurableSet A →
      Q' A ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * ε)) * Q A +
        ENNReal.ofReal (δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))) :
    probabilityTV Q Q' ≤ ENNReal.ofReal (min 1
      (Real.exp ((r : ℝ) * ε) - 1 +
        δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))) := by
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
  rw [show ENNReal.ofReal (min 1 (Real.exp ((r : ℝ) * ε) - 1 +
        δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε)))
      = min 1 (ENNReal.ofReal (Real.exp ((r : ℝ) * ε) - 1 +
        δ * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε))) by
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]]
  exact le_min (probabilityTV_le_one Q Q') htv

/-! ## B. Profile bookkeeping

The factor/defect pair of `Privacy/Profile.lean` is identified with `e^{κd}` /
`Δ_κ(d)`, and the two are recombined into `φ_κ` using the existing
`dpProfile_factor_sub_one_add_delta`. -/

/-- The `κ`-profile factor is literally `e^{κd}`; recorded so that the
coefficient limits can be read as profile limits. -/
theorem profileFactor_eq_ofReal_exp (κ d : ℝ) :
    profileFactor κ d = ENNReal.ofReal (Real.exp (κ * d)) := rfl

/-- The `κ`-profile defect is literally the profile defect `Δ_κ(d)`; recorded so
that the chain-defect limit can be read as a profile-defect limit. -/
theorem profileDefect_eq_ofReal_dpProfileDelta (κ d : ℝ) :
    profileDefect κ d = ENNReal.ofReal (dpProfileDelta κ d) := rfl

/-- `ω_κ(d) = 1 ∧ φ_κ(d)`, by definition. -/
theorem dpProfileOmega_eq_min_phi (κ d : ℝ) :
    dpProfileOmega κ d = min 1 (dpProfilePhi κ d) := rfl

/-- The `ℝ≥0∞` form of the profile recombination
`e^{κd} - 1 + Δ_κ(d) = φ_κ(d)`: the `toReal` values of the profile factor and
defect add up to the integral profile.  The analytic content is the reused
`FormalDP.dpProfile_factor_sub_one_add_delta`. -/
theorem ofReal_toReal_profileFactor_sub_one_add_profileDefect {κ d : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    ENNReal.ofReal ((profileFactor κ d).toReal - 1 + (profileDefect κ d).toReal) =
      ENNReal.ofReal (dpProfilePhi κ d) := by
  simp only [profileFactor, profileDefect]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (dpProfileDelta_nonneg hκ hκ1 hd)]
  congr 1
  exact dpProfile_factor_sub_one_add_delta hκ hκ1 hd

/-! ## C. The sharp modulus for the count-readout channel -/

/-- The two shortest-chain lengths of a count-profile pair agree: both equal the
half-`L¹` distance.  Needed because the two ordered chain bounds must be stated
with the *same* step count. -/
theorem countSurplus_comm {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (c c' : DatasetCountProfile X n) :
    countSurplus c c' = countSurplus c' c := by
  apply Nat.cast_injective (R := ℝ)
  rw [countSurplus_cast_eq_halfL1, countSurplus_cast_eq_halfL1, countProfileHalfL1_comm]

/-- Sharp companion of `Mechanism.countReadoutChannel_probabilityTV_le_modulus`:
the count-readout channel obeys the *raw* group-privacy modulus at the shortest
replacement count `r = countSurplus c c'`, i.e. with the unscaled budget `ε`
rather than the relaxed `2γ`-scaled budget.

The right-hand side converges to `ω_κ(γ_n r)` under the transition-regime
scalings (`tendsto_approxDPFactor_pow`, `tendsto_approxDPDefect_geom`), which is
what the crude `countChannelModulus` cannot do. -/
theorem Mechanism.countReadoutChannel_probabilityTV_le_sharp
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile X n) :
    probabilityTV (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal (min 1 (Real.exp ((countSurplus c c' : ℝ) * ε) - 1 +
        δ * ∑ j ∈ Finset.range (countSurplus c c'), Real.exp ((j : ℝ) * ε))) := by
  have hpath : CountProfileReach c c' (countSurplus c c') :=
    countProfileReach_countSurplus c c'
  have hpath' : CountProfileReach c' c (countSurplus c c') := by
    rw [countSurplus_comm]
    exact countProfileReach_countSurplus c' c
  have hfac : approxDPFactor ε ^ (countSurplus c c') =
      ENNReal.ofReal (Real.exp ((countSurplus c c' : ℝ) * ε)) := by
    rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_pos ε).le,
      ← Real.exp_natCast_mul (countSurplus c c') ε]
  have hdef : approxDPDefect δ * approxDPGeom (approxDPFactor ε) (countSurplus c c') =
      ENNReal.ofReal (δ * ∑ j ∈ Finset.range (countSurplus c c'),
        Real.exp ((j : ℝ) * ε)) := by
    rw [approxDPDefect, approxDPGeom_eq_sum, approxDPFactor]
    rw [show (∑ j ∈ Finset.range (countSurplus c c'), ENNReal.ofReal (Real.exp ε) ^ j) =
        ∑ j ∈ Finset.range (countSurplus c c'), ENNReal.ofReal ((Real.exp ε) ^ j) from
      Finset.sum_congr rfl (fun j _ => (ENNReal.ofReal_pow (Real.exp_pos ε).le j).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg (Real.exp_pos ε).le j),
      ← ENNReal.ofReal_mul hδ]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [← Real.exp_natCast_mul j ε])
  refine probabilityTV_le_of_chain_bounds_sharp
    (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') hε hδ ?_ ?_
  · intro A hA
    have h := M.countReadoutChannel_chain_bound f hf hM hε hδ hpath A hA
    rwa [hfac, hdef] at h
  · intro A hA
    have h := M.countReadoutChannel_chain_bound f hf hM hε hδ hpath' A hA
    rwa [hfac, hdef] at h

/-! ## D. The coefficient limits -/

/-- The chain factor converges to the profile factor:
`(approxDPFactor (ε n)) ^ (r n) → profileFactor κ d` whenever `ε n / γ n → κ`
and `(r n) γ n → d`.  This is the limit identification of the multiplicative
coefficient in `eq:multinomial-group-privacy`, in the `ℝ≥0∞` form required by
`exists_common_profile_subseq_of_eventually_affine`. -/
theorem tendsto_approxDPFactor_pow {ε γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hγ : ∀ n, γ n ≠ 0)
    (hκ : Tendsto (fun n => ε n / γ n) atTop (𝓝 κ))
    (hd : Tendsto (fun n => (r n : ℝ) * γ n) atTop (𝓝 d)) :
    Tendsto (fun n => approxDPFactor (ε n) ^ r n) atTop (𝓝 (profileFactor κ d)) := by
  have hrε : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d)) :=
    tendsto_natCast_mul_of_tendsto hγ hκ hd
  have hexp : Tendsto (fun n => Real.exp ((r n : ℝ) * ε n)) atTop
      (𝓝 (Real.exp (κ * d))) :=
    (Real.continuous_exp.tendsto (κ * d)).comp hrε
  have hof : Tendsto (fun n => ENNReal.ofReal (Real.exp ((r n : ℝ) * ε n))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (κ * d)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hexp
  have hfun : (fun n => approxDPFactor (ε n) ^ r n) =
      fun n => ENNReal.ofReal (Real.exp ((r n : ℝ) * ε n)) := by
    funext n
    rw [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_pos (ε n)).le,
      ← Real.exp_natCast_mul (r n) (ε n)]
  rw [hfun, profileFactor]
  exact hof

/-- The chain defect converges to the profile defect:
`approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (r n) → profileDefect κ d`
under the transition-regime scalings.  This is the `ℝ≥0∞` packaging of
`FormalDP.tendsto_approxDPGeom_of_tendsto` (`eq:multinomial-group-privacy`). -/
theorem tendsto_approxDPDefect_geom {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {κ d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hκ : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (hrε : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d))) :
    Tendsto (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (r n))
      atTop (𝓝 (profileDefect κ d)) := by
  have hreal := tendsto_approxDPGeom_of_tendsto hεpos hγ hscale hκ hκpos hrε
  have hof : Tendsto
      (fun n => ENNReal.ofReal (δ n * ∑ j ∈ Finset.range (r n),
        Real.exp ((j : ℝ) * ε n))) atTop (𝓝 (ENNReal.ofReal (dpProfileDelta κ d))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hfun : (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (r n)) =
      fun n => ENNReal.ofReal (δ n * ∑ j ∈ Finset.range (r n),
        Real.exp ((j : ℝ) * ε n)) := by
    funext n
    rw [approxDPDefect, approxDPGeom_eq_sum, approxDPFactor]
    rw [show (∑ j ∈ Finset.range (r n), ENNReal.ofReal (Real.exp (ε n)) ^ j) =
        ∑ j ∈ Finset.range (r n), ENNReal.ofReal ((Real.exp (ε n)) ^ j) from
      Finset.sum_congr rfl
        (fun j _ => (ENNReal.ofReal_pow (Real.exp_pos (ε n)).le j).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun j _ => pow_nonneg (Real.exp_pos (ε n)).le j),
      ← ENNReal.ofReal_mul (hδ n)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [← Real.exp_natCast_mul j (ε n)])
  rw [hfun, profileDefect]
  exact hof

/-- The elementary ratio limit `ε / (e^ε - 1) → 1` along nondegenerate budgets,
squeezed between `e^{-ε}` and `1`.  The hypothesis `0 < ε n` is not removable:
`0 / (e^0 - 1) = 0`. -/
theorem tendsto_self_div_exp_sub_one {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ε n / (Real.exp (ε n) - 1)) atTop (𝓝 1) := by
  have hden : ∀ n, 0 < Real.exp (ε n) - 1 := by
    intro n
    have h : 1 < Real.exp (ε n) := Real.one_lt_exp_iff.mpr (hεpos n)
    linarith
  have hneg : Tendsto (fun n => -(ε n)) atTop (𝓝 0) := by simpa using hε.neg
  have hlower : Tendsto (fun n => Real.exp (-(ε n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro n
    rw [le_div_iff₀ (hden n)]
    have hone : Real.exp (-(ε n)) * Real.exp (ε n) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hgoal : Real.exp (-(ε n)) * (Real.exp (ε n) - 1) =
        1 - Real.exp (-(ε n)) := by
      rw [mul_sub, hone, mul_one]
    rw [hgoal]
    linarith [Real.add_one_le_exp (-(ε n))]
  · intro n
    rw [div_le_iff₀ (hden n), one_mul]
    linarith [Real.add_one_le_exp (ε n)]

/-- The budget-share limit follows from the manuscript's `κ_n` limit: if
`(e^{ε n} - 1) / γ n → κ` and `ε n → 0`, then `ε n / γ n → κ` as well.  This is
the step that lets the count-channel *exponent* limit `(r n) ε n → κ d` be read
off through `tendsto_natCast_mul_of_tendsto`, which is stated with the share
`ε n / γ n` rather than with `κ_n`. -/
theorem tendsto_div_of_exp_ratio {ε γ : ℕ → ℝ} {κ : ℝ} (hεpos : ∀ n, 0 < ε n)
    (hγ : ∀ n, γ n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (h : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) :
    Tendsto (fun n => ε n / γ n) atTop (𝓝 κ) := by
  have hdecomp : (fun n => ε n / γ n) =
      fun n => ((Real.exp (ε n) - 1) / γ n) * (ε n / (Real.exp (ε n) - 1)) := by
    funext n
    have hne : Real.exp (ε n) - 1 ≠ 0 := by
      have h1 : Real.exp (ε n) ≠ 1 := fun hcon =>
        (hεpos n).ne' ((Real.exp_eq_one_iff (ε n)).mp hcon)
      exact sub_ne_zero.mpr h1
    field_simp [hγ n, hne]
  rw [hdecomp]
  have h1 := tendsto_self_div_exp_sub_one hεpos hε
  have h2 := h.mul h1
  simpa using h2

/-- The manuscript's `κ_n` limit forces vanishing budgets: from
`(e^{ε n} - 1) / γ n → κ` and `γ n → 0` one gets `e^{ε n} - 1 → 0`, hence
`ε n = log (e^{ε n}) → 0`. -/
theorem tendsto_zero_of_tendsto_exp_ratio {ε γ : ℕ → ℝ} {κ : ℝ}
    (hγ : ∀ n, γ n ≠ 0) (hγ0 : Tendsto γ atTop (𝓝 0))
    (h : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) :
    Tendsto ε atTop (𝓝 0) := by
  have hprod : Tendsto (fun n => ((Real.exp (ε n) - 1) / γ n) * γ n) atTop
      (𝓝 (κ * 0)) := h.mul hγ0
  have heq : (fun n => ((Real.exp (ε n) - 1) / γ n) * γ n) =
      fun n => Real.exp (ε n) - 1 := by
    funext n
    rw [div_mul_cancel₀ _ (hγ n)]
  rw [heq, mul_zero] at hprod
  have hexp1 : Tendsto (fun n => Real.exp (ε n)) atTop (𝓝 1) := by
    simpa using hprod.add_const 1
  have hlog : Tendsto (fun n => Real.log (Real.exp (ε n))) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (x := 1) (by norm_num)).tendsto.comp hexp1
  simpa [Real.log_exp, Real.log_one] using hlog

/-! ## E. The sharp limsup bound for count-readout laws -/

/-- **The `hTV` producer.**  For two count-readout laws along a family of count
profiles whose scaled half-`L¹` distance converges to `dlim x y`, the limiting
total variation is bounded by the *sharp* modulus `ω_κ (dlim x y)` rather than
by the relaxed `Ω`.

The two coefficient limits are explicit inputs, so this form covers the `κ = 0`
endpoint as well; `..._of_tendsto` below derives them from the manuscript's
regime hypotheses when `0 < κ`. -/
theorem limsup_probabilityTV_countReadoutChannel_le_profileOmega
    {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : ι → (n : ℕ) → DatasetCountProfile X n)
    {ε δ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (dlim : ι → ι → ℝ) (x y : ι) (hdlim : 0 ≤ dlim x y)
    (hexp : Tendsto (fun n => Real.exp ((countSurplus (C x n) (C y n) : ℝ) * ε n)) atTop
      (𝓝 (Real.exp (κ * dlim x y))))
    (hdef : Tendsto (fun n => δ n * ∑ j ∈ Finset.range (countSurplus (C x n) (C y n)),
      Real.exp ((j : ℝ) * ε n)) atTop (𝓝 (dpProfileDelta κ (dlim x y)))) :
    limsup (fun n => probabilityTV ((M n).countReadoutChannel (f n) (hf n) (C x n))
      ((M n).countReadoutChannel (f n) (hf n) (C y n))) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ (dlim x y)) := by
  have hpoint : ∀ nn, probabilityTV ((M nn).countReadoutChannel (f nn) (hf nn) (C x nn))
      ((M nn).countReadoutChannel (f nn) (hf nn) (C y nn)) ≤
      ENNReal.ofReal (min 1
        (Real.exp ((countSurplus (C x nn) (C y nn) : ℝ) * ε nn) - 1 +
          δ nn * ∑ j ∈ Finset.range (countSurplus (C x nn) (C y nn)),
            Real.exp ((j : ℝ) * ε nn))) :=
    fun nn => Mechanism.countReadoutChannel_probabilityTV_le_sharp (M nn) (f nn) (hf nn)
      (hM nn) (hε nn) (hδ nn) (C x nn) (C y nn)
  have hreal : Tendsto (fun nn => min 1
      (Real.exp ((countSurplus (C x nn) (C y nn) : ℝ) * ε nn) - 1 +
        δ nn * ∑ j ∈ Finset.range (countSurplus (C x nn) (C y nn)),
          Real.exp ((j : ℝ) * ε nn))) atTop (𝓝 (dpProfileOmega κ (dlim x y))) := by
    have h1 : Tendsto (fun nn => Real.exp ((countSurplus (C x nn) (C y nn) : ℝ) * ε nn) - 1)
        atTop (𝓝 (Real.exp (κ * dlim x y) - 1)) := hexp.sub_const 1
    have h2 := h1.add hdef
    have hphi : Real.exp (κ * dlim x y) - 1 + dpProfileDelta κ (dlim x y)
        = dpProfilePhi κ (dlim x y) :=
      dpProfile_factor_sub_one_add_delta hκ0 hκ1 hdlim
    rw [hphi] at h2
    simpa [dpProfileOmega] using tendsto_const_nhds.min h2
  have hlim : Tendsto (fun nn => ENNReal.ofReal (min 1
      (Real.exp ((countSurplus (C x nn) (C y nn) : ℝ) * ε nn) - 1 +
        δ nn * ∑ j ∈ Finset.range (countSurplus (C x nn) (C y nn)),
          Real.exp ((j : ℝ) * ε nn)))) atTop
      (𝓝 (ENNReal.ofReal (dpProfileOmega κ (dlim x y)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  calc limsup (fun nn => probabilityTV ((M nn).countReadoutChannel (f nn) (hf nn) (C x nn))
        ((M nn).countReadoutChannel (f nn) (hf nn) (C y nn))) atTop
      ≤ limsup (fun nn => ENNReal.ofReal (min 1
          (Real.exp ((countSurplus (C x nn) (C y nn) : ℝ) * ε nn) - 1 +
            δ nn * ∑ j ∈ Finset.range (countSurplus (C x nn) (C y nn)),
              Real.exp ((j : ℝ) * ε nn)))) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hpoint)
    _ = ENNReal.ofReal (dpProfileOmega κ (dlim x y)) := hlim.limsup_eq

/-- The manuscript-hypotheses form of
`limsup_probabilityTV_countReadoutChannel_le_profileOmega`: under
`γ_n = e^{ε_n} - 1 + δ_n`, `κ_n → κ > 0`, `γ_n → 0` and the count-lattice
normalisation `(countSurplus (C x n) (C y n)) γ_n → dlim x y`, the sharp modulus
`ω_κ` bounds the limsup.

The budget share `ε n / γ n → κ` is *derived* from `κ_n → κ` by
`tendsto_div_of_exp_ratio`, not assumed. -/
theorem limsup_probabilityTV_countReadoutChannel_le_profileOmega_of_tendsto
    {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : ι → (n : ℕ) → DatasetCountProfile X n)
    {ε δ γ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκlim : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (dlim : ι → ι → ℝ)
    (hdist : ∀ x y : ι, Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * γ n) atTop
      (𝓝 (dlim x y)))
    (x y : ι) (hdlim : 0 ≤ dlim x y) :
    limsup (fun n => probabilityTV ((M n).countReadoutChannel (f n) (hf n) (C x n))
      ((M n).countReadoutChannel (f n) (hf n) (C y n))) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ (dlim x y)) := by
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim
  have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 κ) :=
    tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim
  have hrε : Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * ε n) atTop
      (𝓝 (κ * dlim x y)) :=
    tendsto_natCast_mul_of_tendsto hγ hεγ (hdist x y)
  exact limsup_probabilityTV_countReadoutChannel_le_profileOmega M f hf C hM hε hδ
    hκ0 hκ1 dlim x y hdlim ((Real.continuous_exp.tendsto (κ * dlim x y)).comp hrε)
    (tendsto_approxDPGeom_of_tendsto hεpos hγ hscale hκlim hκpos hrε)

/-! ## F. Producers for the dense-kernel assembly -/

/-- The count-readout law of a count profile, packaged as a `ProbabilityMeasure`.
Stated as a definition rather than an inline subtype constructor so that the
statements below can name it as a plain application. -/
def countReadoutLaw {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Fintype X] [MeasurableSingletonClass X]
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : ι → (n : ℕ) → DatasetCountProfile X n) (i : ι) (n : ℕ) : ProbabilityMeasure Z :=
  ⟨(M n).countReadoutChannel (f n) (hf n) (C i n), by infer_instance⟩

@[simp] theorem countReadoutLaw_coe {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Fintype X] [MeasurableSingletonClass X]
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : ι → (n : ℕ) → DatasetCountProfile X n) (i : ι) (n : ℕ) :
    ((countReadoutLaw M f hf C i n : ProbabilityMeasure Z) : Measure Z) =
      (M n).countReadoutChannel (f n) (hf n) (C i n) := rfl

/-- **The `hineq` producer.**  The finite-`n` eventwise affine inequality for the
count-readout channel, with the raw chain coefficients
`approxDPFactor (ε n) ^ countSurplus (C i n) (C j n)` and
`approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (countSurplus _ _)`.

This is the general finite-alphabet form of the eventwise hypothesis of
`exists_common_profile_subseq_of_eventually_affine`.  It replaces the `Bool`-only
`conditionalCountLaw_event_le_of_shortest` /
`conditionalCountLaw_event_le_of_bool_distance_approx` pair of
`PrivateStatistics/DPConditionalCount.lean`, which routes the step count through
`Int.natAbs` of the single `true`-coordinate difference. -/
theorem Mechanism.countReadoutChannel_event_le_of_chain
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile X n) (A : Set Z) (hA : MeasurableSet A) :
    M.countReadoutChannel f hf c A ≤
      approxDPFactor ε ^ countSurplus c c' * M.countReadoutChannel f hf c' A +
        approxDPDefect δ * approxDPGeom (approxDPFactor ε) (countSurplus c c') :=
  M.countReadoutChannel_chain_bound f hf hM hε hδ (countProfileReach_countSurplus c c') A hA

/-- **The `hc` / `hb` producers.**  Under the transition-regime scalings the two
finite-`n` coefficient sequences converge to the profile factor `e^{κ d}` and
the profile defect `Δ_κ(d)`, which is exactly the requirement `hc` / `hb` of
`exists_common_profile_subseq_dense_kernel_of_approximating_family` (and of
`exists_common_profile_subseq_of_eventually_affine`).

The two limits are returned as a conjunction so that a caller can use one and
discard the other; both are needed by the assembly below. -/
theorem countReadoutChannel_coefficients_tendsto
    {X ι : Type*} [Fintype X] [DecidableEq X]
    (C : ι → (n : ℕ) → DatasetCountProfile X n)
    {ε δ γ : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    {κ : ℝ} (hκlim : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ))
    (hκpos : 0 < κ) (dlim : ι → ι → ℝ)
    (hdist : ∀ x y : ι, Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * γ n) atTop
      (𝓝 (dlim x y)))
    (x y : ι) :
    Tendsto (fun n => approxDPFactor (ε n) ^ countSurplus (C x n) (C y n)) atTop
        (𝓝 (profileFactor κ (dlim x y))) ∧
      Tendsto (fun n => approxDPDefect (δ n) *
        approxDPGeom (approxDPFactor (ε n)) (countSurplus (C x n) (C y n))) atTop
        (𝓝 (profileDefect κ (dlim x y))) := by
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim
  have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 κ) :=
    tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim
  have hrε : Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * ε n) atTop
      (𝓝 (κ * dlim x y)) :=
    tendsto_natCast_mul_of_tendsto hγ hεγ (hdist x y)
  exact ⟨tendsto_approxDPFactor_pow hγ hεγ (hdist x y),
    tendsto_approxDPDefect_geom hεpos hδ hγ hscale hκlim hκpos hrε⟩

/-- **The assembly.**  A countable dense family of count-readout laws, together
with a model slice whose laws are also realised as count readouts of profiles at
the model distances, produces a common subsequence and an ambient profile kernel
with the sharp `ω_κ` control.

This is `exists_common_profile_subseq_dense_kernel_of_approximating_family`
(`PrivateStatistics/CompactProfileSelection.lean`) fed by the producers of
this file: `hineq` from `Mechanism.countReadoutChannel_event_le_of_chain`,
`hc`/`hb` from `countReadoutChannel_coefficients_tendsto`, and `hTV` from
`limsup_probabilityTV_countReadoutChannel_le_profileOmega_of_tendsto`.

The two index families are kept separate (`C` on the dense set `D`, `C'` on the
model slice `Θ`) because the `hTV` comparison is a *cross* comparison; a single
`E`-indexed family would not be able to realise both at once.  In the `Papers`
layer both are supplied by `countChannelLatticeIndex` applied to, respectively,
the limiting lattice points and the lattice shadow of the model points. -/
theorem exists_common_profile_subseq_dense_kernel_of_countReadoutChannel
    {X Y Z E Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Z] [T2Space Z] [BorelSpace Z] [SecondCountableTopology Z]
    [CompactSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : D → (n : ℕ) → DatasetCountProfile X n)
    (C' : Θ → (n : ℕ) → DatasetCountProfile X n)
    (a : Θ → E)
    {ε δ γ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκlim : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 κ)) (hκpos : 0 < κ)
    (hdistD : ∀ i j : D, Tendsto (fun n => (countSurplus (C i n) (C j n) : ℝ) * γ n) atTop
      (𝓝 (dist (i : E) (j : E))))
    (hdistΘ : ∀ (θ : Θ) (d : D), Tendsto
      (fun n => (countSurplus (C' θ n) (C d n) : ℝ) * γ n) atTop
      (𝓝 (dist (a θ) (d : E)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ E Z,
        (∀ d : D, Tendsto (fun n => countReadoutLaw M f hf C d (u n)) atTop
          (𝓝 (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z))) ∧
        (∀ θ : Θ, Tendsto (fun n => countReadoutLaw M f hf C' θ (u n)) atTop
          (𝓝 (⟨K.kernel (a θ), inferInstance⟩ : ProbabilityMeasure Z))) := by
  let μD : D → ℕ → ProbabilityMeasure Z := countReadoutLaw M f hf C
  let ν : Θ → ℕ → ProbabilityMeasure Z := countReadoutLaw M f hf C'
  let c : D → D → ℕ → ENNReal := fun i j n =>
    approxDPFactor (ε n) ^ countSurplus (C i n) (C j n)
  let b : D → D → ℕ → ENNReal := fun i j n =>
    approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (countSurplus (C i n) (C j n))
  have hineq : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := Mechanism.countReadoutChannel_event_le_of_chain (M n) (f n) (hf n)
      (hM n) (hε n) (hδ n) (C i n) (C j n) A hA
    simpa [μD, c, b] using h
  have hc : ∀ i j, Tendsto (c i j) atTop (𝓝 (profileFactor κ (dist (i : E) (j : E)))) := by
    intro i j
    exact (countReadoutChannel_coefficients_tendsto C hεpos hδ hγ hscale hγ0 hκlim hκpos
      (fun x y : D => dist (x : E) (y : E)) hdistD i j).1
  have hb : ∀ i j, Tendsto (b i j) atTop (𝓝 (profileDefect κ (dist (i : E) (j : E)))) := by
    intro i j
    exact (countReadoutChannel_coefficients_tendsto C hεpos hδ hγ hscale hγ0 hκlim hκpos
      (fun x y : D => dist (x : E) (y : E)) hdistD i j).2
  have hTV : ∀ θ d, limsup
      (fun n => probabilityTV (ν θ n : Measure Z) (μD d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ (dist (a θ) (d : E))) := by
    intro θ d
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim
    have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 κ) :=
      tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim
    have hrε : Tendsto (fun n => (countSurplus (C' θ n) (C d n) : ℝ) * ε n) atTop
        (𝓝 (κ * dist (a θ) (d : E))) :=
      tendsto_natCast_mul_of_tendsto hγ hεγ (hdistΘ θ d)
    have hmain := limsup_probabilityTV_countReadoutChannel_le_profileOmega M f hf
      (fun s : Sum Θ D => Sum.elim C' C s) hM hε hδ hκ0 hκ1
      (fun x y : Sum Θ D => dist (Sum.elim a (fun d : D => (d : E)) x)
        (Sum.elim a (fun d : D => (d : E)) y))
      (Sum.inl θ) (Sum.inr d) dist_nonneg
      ((Real.continuous_exp.tendsto (κ * dist (a θ) (d : E))).comp hrε)
      (tendsto_approxDPGeom_of_tendsto hεpos hγ hscale hκlim hκpos hrε)
    simpa [ν, μD, Sum.elim_inl, Sum.elim_inr] using hmain
  obtain ⟨u, hu, K, hdense, hall⟩ :=
    exists_common_profile_subseq_dense_kernel_of_approximating_family
      hD hDense κ hκ0 hκ1 μD c b hc hb hineq a ν hTV
  exact ⟨u, hu, K, hdense, hall⟩

/-! ## G. The `κ = 0` endpoint

`tendsto_approxDPGeom_of_tendsto` needs `0 < κ`, so everything above is stated for
`0 < κ ≤ 1`.  This section closes the endpoint `κ = 0` *without* touching that
theorem and *without* weakening the conclusion: the route below never divides by
`κ`.

The key point is that `κ = 0` is not a degenerate relaxation but the actual
regime `κ_n → 0` of `eq:all-regime-limits`, for which the raw chain defect
`δ_n ∑_{j<r_n} e^{j ε_n}` still converges — to `Δ_0(d) = φ_0(d) = d`, so the
sharp modulus is `ω_0(d) = 1 ∧ d`, the unrelaxed local modulus.

The mechanism is algebraic rather than analytic.  Split the defect along
`hscale`, `δ_n = γ_n - (e^{ε_n} - 1)`, so that

`δ_n ∑_{j<r_n} e^{j ε_n} = γ_n ∑_{j<r_n} e^{j ε_n} - (e^{r_n ε_n} - 1)`,

using the finite geometric identity `(e^ε - 1) ∑_{j<r} e^{j ε} = e^{r ε} - 1`
(`FormalDP.exp_sub_one_mul_sum_exp`).  The second term vanishes because
`r_n ε_n → 0`; the first converges to `d` because the exponential sum is
squeezed by `r_n ≤ ∑_{j<r_n} e^{j ε_n} ≤ r_n e^{r_n ε_n}` and
`γ_n r_n → d` (`FormalDP.tendsto_mul_sum_exp_of_mul_tendsto`).  So no division by `κ`
is ever performed, and `hεpos` is needed only for the existing ratio lemmas. -/

/-- The finite geometric identity behind the `κ = 0` endpoint: multiplying the
exponential sum by `e^ε - 1` telescopes it to `e^{r ε} - 1`.  Valid for all `ε`
(including `ε = 0` and `r = 0`), so no nondegeneracy hypothesis is needed. -/
theorem exp_sub_one_mul_sum_exp (ε : ℝ) (r : ℕ) :
    (Real.exp ε - 1) * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * ε) =
      Real.exp ((r : ℝ) * ε) - 1 := by
  have hpow : ∀ j : ℕ, Real.exp ((j : ℝ) * ε) = (Real.exp ε) ^ j := fun j =>
    Real.exp_natCast_mul j ε
  rw [Finset.sum_congr rfl (fun j _ => hpow j), mul_geom_sum, hpow r]

/-- **The `κ = 0` squeeze.**  Under `γ_n r_n → d` and `r_n ε_n → 0` the scaled
exponential sum `γ_n ∑_{j < r n} e^{j ε_n}` still converges to `d` — this is the
step that replaces the prohibited division by `κ`.

Both bounds are elementary: each summand lies in `[1, e^{r_n ε_n}]` because
`ε_n ≥ 0` and `j < r_n`, so the sum itself lies in `[r_n, r_n e^{r_n ε_n}]`; the
multiplier `γ_n` is nonnegative, so the sandwich survives multiplication, and the
upper bound converges to `d · e^0 = d`. -/
theorem tendsto_mul_sum_exp_of_mul_tendsto {ε γ : ℕ → ℝ} {r : ℕ → ℕ} {d : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hγnn : ∀ n, 0 ≤ γ n)
    (hdist : Tendsto (fun n => (r n : ℝ) * γ n) atTop (𝓝 d))
    (hx : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 0)) :
    Tendsto (fun n => γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 d) := by
  have hlow : ∀ n, (r n : ℝ) * γ n ≤
      γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) := by
    intro n
    have h1 : (r n : ℝ) ≤ ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) := by
      calc (r n : ℝ) = ∑ _j ∈ Finset.range (r n), (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) :=
            Finset.sum_le_sum (fun j _ =>
              Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) (hε n)))
    calc (r n : ℝ) * γ n = γ n * (r n : ℝ) := by ring
      _ ≤ γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) :=
          mul_le_mul_of_nonneg_left h1 (hγnn n)
  have hup : ∀ n, γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) ≤
      ((r n : ℝ) * γ n) * Real.exp ((r n : ℝ) * ε n) := by
    intro n
    have h1 : ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) ≤
        ∑ _j ∈ Finset.range (r n), Real.exp ((r n : ℝ) * ε n) :=
      Finset.sum_le_sum (fun j hj => by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj)) (hε n))
    calc γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n)
        ≤ γ n * ∑ _j ∈ Finset.range (r n), Real.exp ((r n : ℝ) * ε n) :=
          mul_le_mul_of_nonneg_left h1 (hγnn n)
      _ = γ n * ((r n : ℝ) * Real.exp ((r n : ℝ) * ε n)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((r n : ℝ) * γ n) * Real.exp ((r n : ℝ) * ε n) := by ring
  have hupper : Tendsto (fun n => ((r n : ℝ) * γ n) * Real.exp ((r n : ℝ) * ε n))
      atTop (𝓝 d) := by
    have h := hdist.mul ((Real.continuous_exp.tendsto (0 : ℝ)).comp hx)
    simpa [Function.comp_def, mul_zero, Real.exp_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hdist hupper hlow hup

/-- **The `κ = 0` defect limit.**  From `κ_n = (e^{ε_n} - 1)/γ_n → 0` the raw
chain defect converges to `Δ_0(d) = d`, i.e. the *unrelaxed* modulus, so the
sharp `ω_0(d) = 1 ∧ d` is available at this endpoint.

Route: `ε_n → 0` (`tendsto_zero_of_tendsto_exp_ratio`), then
`ε_n/γ_n → 0` (`tendsto_div_of_exp_ratio`), then `r_n ε_n → 0` from
`r_n ε_n = (r_n γ_n)(ε_n/γ_n)`; the defect is decomposed by `hscale` and the
geometric identity, and the remaining scaled sum is controlled by
`tendsto_mul_sum_exp_of_mul_tendsto`.  No division by `κ` occurs. -/
theorem tendsto_delta_mul_sum_exp_of_exp_ratio_zero {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hκlim0 : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 0))
    (hdist : Tendsto (fun n => (r n : ℝ) * γ n) atTop (𝓝 d)) (hd : 0 ≤ d) :
    Tendsto (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 (dpProfileDelta 0 d)) := by
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim0
  have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 0) :=
    tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim0
  have hx : Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n => ((r n : ℝ) * γ n) * (ε n / γ n)) atTop (𝓝 0) := by
      simpa using hdist.mul hεγ
    refine hprod.congr' (Eventually.of_forall (fun n => ?_))
    field_simp [hγ n]
  have hγnn : ∀ n, 0 ≤ γ n := fun n => by
    rw [hscale n]
    exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp (hεpos n).le)) (hδ n)
  have hmain : Tendsto (fun n => γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n))
      atTop (𝓝 d) :=
    tendsto_mul_sum_exp_of_mul_tendsto (fun n => (hεpos n).le) hγnn hdist hx
  have hexp : Tendsto (fun n => Real.exp ((r n : ℝ) * ε n) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.exp ((r n : ℝ) * ε n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto (0 : ℝ)).comp hx
    simpa using h1.sub_const 1
  have hdecomp : ∀ n, δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) =
      γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) -
        (Real.exp ((r n : ℝ) * ε n) - 1) := by
    intro n
    have hδeq : δ n = γ n - (Real.exp (ε n) - 1) := by
      have := hscale n
      linarith
    rw [hδeq, sub_mul, exp_sub_one_mul_sum_exp]
  have hlim : Tendsto (fun n => γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) -
      (Real.exp ((r n : ℝ) * ε n) - 1)) atTop (𝓝 d) := by
    have h := hmain.sub hexp
    simpa using h
  rw [show (fun n => δ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n)) =
      fun n => γ n * ∑ j ∈ Finset.range (r n), Real.exp ((j : ℝ) * ε n) -
        (Real.exp ((r n : ℝ) * ε n) - 1) from funext hdecomp,
    dpProfileDelta_zero hd]
  exact hlim

/-- The `ℝ≥0∞`-shaped `κ = 0` companion of `tendsto_approxDPDefect_geom`: the
chain defect converges to `profileDefect 0 d`.  The factor limit needs no new
work — `tendsto_approxDPFactor_pow` never divides by `κ`. -/
theorem tendsto_approxDPDefect_geom_kappa_zero {ε δ γ : ℕ → ℝ} {r : ℕ → ℕ} {d : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hκlim0 : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 0))
    (hdist : Tendsto (fun n => (r n : ℝ) * γ n) atTop (𝓝 d)) (hd : 0 ≤ d) :
    Tendsto (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (r n))
      atTop (𝓝 (profileDefect 0 d)) := by
  have hreal := tendsto_delta_mul_sum_exp_of_exp_ratio_zero hεpos hδ hγ hscale hγ0 hκlim0
    hdist hd
  have hof : Tendsto
      (fun n => ENNReal.ofReal (δ n * ∑ j ∈ Finset.range (r n),
        Real.exp ((j : ℝ) * ε n))) atTop (𝓝 (ENNReal.ofReal (dpProfileDelta 0 d))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hfun : (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (r n)) =
      fun n => ENNReal.ofReal (δ n * ∑ j ∈ Finset.range (r n),
        Real.exp ((j : ℝ) * ε n)) := by
    funext n
    rw [approxDPDefect, approxDPGeom_eq_sum, approxDPFactor]
    rw [show (∑ j ∈ Finset.range (r n), ENNReal.ofReal (Real.exp (ε n)) ^ j) =
        ∑ j ∈ Finset.range (r n), ENNReal.ofReal ((Real.exp (ε n)) ^ j) from
      Finset.sum_congr rfl
        (fun j _ => (ENNReal.ofReal_pow (Real.exp_pos (ε n)).le j).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun j _ => pow_nonneg (Real.exp_pos (ε n)).le j),
      ← ENNReal.ofReal_mul (hδ n)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [← Real.exp_natCast_mul j (ε n)])
  rw [hfun, profileDefect]
  exact hof

/-- The `κ = 0` companion of `countReadoutChannel_coefficients_tendsto`: the two
finite-`n` chain coefficients converge to `profileFactor 0 d` and
`profileDefect 0 d`. -/
theorem countReadoutChannel_coefficients_tendsto_kappa_zero
    {X ι : Type*} [Fintype X] [DecidableEq X]
    (C : ι → (n : ℕ) → DatasetCountProfile X n)
    {ε δ γ : ℕ → ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hκlim0 : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 0))
    (dlim : ι → ι → ℝ)
    (hdist : ∀ x y : ι, Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * γ n) atTop
      (𝓝 (dlim x y)))
    (x y : ι) (hd : 0 ≤ dlim x y) :
    Tendsto (fun n => approxDPFactor (ε n) ^ countSurplus (C x n) (C y n)) atTop
        (𝓝 (profileFactor 0 (dlim x y))) ∧
      Tendsto (fun n => approxDPDefect (δ n) *
        approxDPGeom (approxDPFactor (ε n)) (countSurplus (C x n) (C y n))) atTop
        (𝓝 (profileDefect 0 (dlim x y))) := by
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim0
  have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 0) :=
    tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim0
  exact ⟨tendsto_approxDPFactor_pow hγ hεγ (hdist x y),
    tendsto_approxDPDefect_geom_kappa_zero hεpos hδ hγ hscale hγ0 hκlim0 (hdist x y) hd⟩

/-- The `κ = 0` companion of
`limsup_probabilityTV_countReadoutChannel_le_profileOmega_of_tendsto`: the same
sharp conclusion, but at the endpoint `ω_0(d) = 1 ∧ d` instead of `ω_κ`.

No `hκpos` is needed; `hκlim0 : κ_n → 0` is all that is used, and the
`hdef` hypothesis of the general form is discharged by
`tendsto_delta_mul_sum_exp_of_exp_ratio_zero`. -/
theorem limsup_probabilityTV_countReadoutChannel_le_profileOmega_of_tendsto_kappa_zero
    {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : ι → (n : ℕ) → DatasetCountProfile X n)
    {ε δ γ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hκlim0 : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 0))
    (dlim : ι → ι → ℝ)
    (hdist : ∀ x y : ι, Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * γ n) atTop
      (𝓝 (dlim x y)))
    (x y : ι) (hdlim : 0 ≤ dlim x y) :
    limsup (fun n => probabilityTV ((M n).countReadoutChannel (f n) (hf n) (C x n))
      ((M n).countReadoutChannel (f n) (hf n) (C y n))) atTop ≤
      ENNReal.ofReal (dpProfileOmega 0 (dlim x y)) := by
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim0
  have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 0) :=
    tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim0
  have hrε : Tendsto (fun n => (countSurplus (C x n) (C y n) : ℝ) * ε n) atTop
      (𝓝 (0 * dlim x y)) :=
    tendsto_natCast_mul_of_tendsto hγ hεγ (hdist x y)
  refine limsup_probabilityTV_countReadoutChannel_le_profileOmega M f hf C hM hε hδ
    le_rfl zero_le_one dlim x y hdlim ?_ ?_
  · simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0 * dlim x y)).comp hrε
  · exact tendsto_delta_mul_sum_exp_of_exp_ratio_zero hεpos hδ hγ hscale hγ0 hκlim0
      (hdist x y) hdlim

/-- The `κ = 0` companion of the assembly
`exists_common_profile_subseq_dense_kernel_of_countReadoutChannel`: the same
dense-kernel conclusion, with the ambient `ProfileKernel 0` and the sharp
endpoint modulus `ω_0` on the `hTV` side.

This closes `lem:finite-window-count-transfer` over the full regime
`κ ∈ [0,1]` at the assembly level: `0 < κ ≤ 1` is
`exists_common_profile_subseq_dense_kernel_of_countReadoutChannel`, and `κ = 0`
is this theorem. -/
theorem exists_common_profile_subseq_dense_kernel_of_countReadoutChannel_kappa_zero
    {X Y Z E Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Z] [T2Space Z] [BorelSpace Z] [SecondCountableTopology Z]
    [CompactSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (M : (n : ℕ) → Mechanism X Y n) (f : (n : ℕ) → Y → Z) (hf : ∀ n, Measurable (f n))
    (C : D → (n : ℕ) → DatasetCountProfile X n)
    (C' : Θ → (n : ℕ) → DatasetCountProfile X n)
    (a : Θ → E)
    {ε δ γ : ℕ → ℝ} (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hεpos : ∀ n, 0 < ε n) (hγ : ∀ n, γ n ≠ 0)
    (hscale : ∀ n, γ n = Real.exp (ε n) - 1 + δ n)
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hκlim0 : Tendsto (fun n => (Real.exp (ε n) - 1) / γ n) atTop (𝓝 0))
    (hdistD : ∀ i j : D, Tendsto (fun n => (countSurplus (C i n) (C j n) : ℝ) * γ n) atTop
      (𝓝 (dist (i : E) (j : E))))
    (hdistΘ : ∀ (θ : Θ) (d : D), Tendsto
      (fun n => (countSurplus (C' θ n) (C d n) : ℝ) * γ n) atTop
      (𝓝 (dist (a θ) (d : E)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel 0 E Z,
        (∀ d : D, Tendsto (fun n => countReadoutLaw M f hf C d (u n)) atTop
          (𝓝 (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z))) ∧
        (∀ θ : Θ, Tendsto (fun n => countReadoutLaw M f hf C' θ (u n)) atTop
          (𝓝 (⟨K.kernel (a θ), inferInstance⟩ : ProbabilityMeasure Z))) := by
  let μD : D → ℕ → ProbabilityMeasure Z := countReadoutLaw M f hf C
  let ν : Θ → ℕ → ProbabilityMeasure Z := countReadoutLaw M f hf C'
  let c : D → D → ℕ → ENNReal := fun i j n =>
    approxDPFactor (ε n) ^ countSurplus (C i n) (C j n)
  let b : D → D → ℕ → ENNReal := fun i j n =>
    approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) (countSurplus (C i n) (C j n))
  have hineq : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := Mechanism.countReadoutChannel_event_le_of_chain (M n) (f n) (hf n)
      (hM n) (hε n) (hδ n) (C i n) (C j n) A hA
    simpa [μD, c, b] using h
  have hc : ∀ i j, Tendsto (c i j) atTop (𝓝 (profileFactor 0 (dist (i : E) (j : E)))) := by
    intro i j
    exact (countReadoutChannel_coefficients_tendsto_kappa_zero C hεpos hδ hγ hscale hγ0
      hκlim0 (fun x y : D => dist (x : E) (y : E)) hdistD i j dist_nonneg).1
  have hb : ∀ i j, Tendsto (b i j) atTop (𝓝 (profileDefect 0 (dist (i : E) (j : E)))) := by
    intro i j
    exact (countReadoutChannel_coefficients_tendsto_kappa_zero C hεpos hδ hγ hscale hγ0
      hκlim0 (fun x y : D => dist (x : E) (y : E)) hdistD i j dist_nonneg).2
  have hTV : ∀ θ d, limsup
      (fun n => probabilityTV (ν θ n : Measure Z) (μD d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega 0 (dist (a θ) (d : E))) := by
    intro θ d
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_zero_of_tendsto_exp_ratio hγ hγ0 hκlim0
    have hεγ : Tendsto (fun n => ε n / γ n) atTop (𝓝 0) :=
      tendsto_div_of_exp_ratio hεpos hγ hε0 hκlim0
    have hrε : Tendsto (fun n => (countSurplus (C' θ n) (C d n) : ℝ) * ε n) atTop
        (𝓝 (0 * dist (a θ) (d : E))) :=
      tendsto_natCast_mul_of_tendsto hγ hεγ (hdistΘ θ d)
    have hmain := limsup_probabilityTV_countReadoutChannel_le_profileOmega M f hf
      (fun s : Sum Θ D => Sum.elim C' C s) hM hε hδ le_rfl zero_le_one
      (fun x y : Sum Θ D => dist (Sum.elim a (fun d : D => (d : E)) x)
        (Sum.elim a (fun d : D => (d : E)) y))
      (Sum.inl θ) (Sum.inr d) dist_nonneg
      (by simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto (0 * dist (a θ) (d : E))).comp hrε)
      (tendsto_delta_mul_sum_exp_of_exp_ratio_zero hεpos hδ hγ hscale hγ0 hκlim0
        (hdistΘ θ d) dist_nonneg)
    simpa [ν, μD, Sum.elim_inl, Sum.elim_inr] using hmain
  obtain ⟨u, hu, K, hdense, hall⟩ :=
    exists_common_profile_subseq_dense_kernel_of_approximating_family
      hD hDense 0 le_rfl zero_le_one μD c b hc hb hineq a ν hTV
  exact ⟨u, hu, K, hdense, hall⟩

end FormalDP
