import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelVector
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteHistogramRelease
import FormalDP.PrivateStatistics.DPCountLatticeModulus
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.LinearAlgebra.Euclidean

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / CountChannelRelease

The privacy half of `lem:finite-window-count-transfer` (transition regime
`0 < λ < ∞`) uses the calibrated count release
in the upper-bound argument.

> Let `η_n` be a deterministic calibration furnished by
> `main-lem:ambient-finite-calibration`, and set `H_n = η_n (C_n - n π₀)`, and
> conditionally draw `Z_n ∼ K_{H_n}`.  One replacement changes `H_n` by
> `η_n (e_i - e_j)`, whose `E_k`-norm is exactly `η_n`.  Thus
> `main-lem:ambient-finite-calibration` makes the release exactly
> `(ε_n, δ_n)`-DP.  At the finitely many earlier indices, use a
> constant-output fallback.  […] This is exactly `(ε_n, δ_n)`-DP by
> post-processing.

## What is formalized here

* `FormalDP.countChannelRelease` — the mechanism `S ↦ K.kernel (q S)` obtained by
  pulling a `ProfileKernel` back along an arbitrary measurable *count query*
  `q`; this is the shape `S ↦ K_{H_n(S)}` of the manuscript.
* `FormalDP.isApproxDP_countChannelRelease` — the privacy certificate, consumed
  through the project's existing `isApproxDP_of_profileKernel_of_calibration`
  (`Setup/DPCalibration.lean`) at the calibrated radius `η_n = dpCalibratedEta`
  that `main-lem:ambient-finite-calibration` furnishes.  No assumption on the
  profile field stronger than `ProfileKernel.profile` is introduced.
* `FormalDP.isApproxDP_countChannelRelease_constFallback` — the constant-output
  fallback at the finitely many degenerate indices, assembled like
  `isApproxDP_estimatorSequence_constFallback`
  (`UpperBounds/DP/HistogramEstimatorPrivacy.lean`).
* `FormalDP.CountChannelVector`, `FormalDP.CountChannelVector.dist_eq_halfL1` — the
  count-lattice input space carrying the manuscript's `E_k` norm `½ ∑_a |u a|`
  as a genuine metric, so the abstract profile-kernel interface applies at the
  count vector with no extra constant.
* `FormalDP.countChannelQuery`, `FormalDP.dist_countChannelQuery_of_adjacent` — the
  concrete input `H_n = η (C_n - n π₀)` and the exact computation behind
  “whose `E_k`-norm is exactly `η_n`”: one replacement moves one cell by `+1`
  and another by `-1`, so the half-`L¹` distance is exactly `1`, and the
  scaled vector has half-`L¹` distance exactly `|η|`.
* `FormalDP.countChannelEstimatorPostprocess`,
  `FormalDP.isApproxDP_countChannelRelease_postprocess` — the deterministic
  post-processing to the original-scale estimator
  `ψ̂_n = ψ(θ₀) + σ_n Π_H(Z_n)`, including the manuscript's loss-weighted
  radial clip `weightedRadialClip`.

## The `E_k` reading

The project's concrete `E_k` objects (`dpPartitionProfileSpace`,
`dpPartitionCellHalfNorm`) live in
`Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition.lean`, which this
module may not import (the architecture forbids `UpperBounds → Efficiency`).
Exactly as in `PrivateStatistics/DPCountLatticeModulus.lean`, the half-`L¹`
formula is therefore the local stand-in for the `E_k` norm, with the link
documented rather than formalized.  Unlike that file, the half-`L¹` formula is
*upgraded here to an actual metric* (`CountChannelVector.dist_eq_halfL1`), so
the halving is not absorbed into the calibration.

## What is *not* here

Only privacy and definitions.  The risk transfer
(`eq:fixed-kernel-profile-transfer`), the state convergence
(`eq:multinomial-state-limit`), the profile TV modulus and the removal of the
target remainder are separate.


-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace FormalDP

variable {X : Type*} {n m : ℕ}

/-! ## The abstract calibrated count release

The count query `q` is any measurable map from datasets into the profile-kernel
input space.  Keeping `q` abstract separates the metric computation
(`dist (q S) (q T) ≤ η`), where the count lattice enters, from the profile
inequality, where the calibration enters. -/

section Abstract

variable [MeasurableSpace X] {Ek : Type*} [PseudoMetricSpace Ek] [MeasurableSpace Ek]

/-- The count channel release: conditionally on the dataset `S`, draw from the
profile kernel `K` at the count input `q S`.  This is the mechanism
`Z_n ∼ K_{H_n}` of the manuscript, with `H_n` left as an abstract measurable
query defined on the whole dataset space. -/
def countChannelRelease {κ : ℝ} (K : ProfileKernel κ Ek (E m))
    (q : Dataset X n → Ek) (hq : Measurable q) : Mechanism X (E m) n :=
  K.mechanism q hq

/-- The release is the profile kernel pulled back along the query. -/
@[simp] theorem countChannelRelease_apply {κ : ℝ} (K : ProfileKernel κ Ek (E m))
    (q : Dataset X n → Ek) (hq : Measurable q) (S : Dataset X n) :
    (countChannelRelease K q hq).kernel S = K.kernel (q S) := rfl

/-- The release is Markov: the profile kernel is Markov and pullback preserves
this. -/
theorem countChannelRelease_isMarkovKernel {κ : ℝ} (K : ProfileKernel κ Ek (E m))
    (q : Dataset X n → Ek) (hq : Measurable q) :
    IsMarkovKernel (countChannelRelease K q hq).kernel :=
  inferInstance

/-- **The calibrated count release is `(ε, δ)`-DP.**

If a single replacement moves the count input by at most the calibrated radius
`dpCalibratedEta κ ε δ` of `main-lem:ambient-finite-calibration`, then the
release is exactly `(ε, δ)`-DP.  This is the manuscript's “Thus
`main-lem:ambient-finite-calibration` makes the release exactly
`(ε_n, δ_n)`-DP”, obtained by consuming the profile event inequality at
`d = dist (q S) (q T)`. -/
theorem isApproxDP_countChannelRelease {κ ε δ : ℝ} (K : ProfileKernel κ Ek (E m))
    (q : Dataset X n → Ek) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdist : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP (countChannelRelease K q hq) ε δ :=
  isApproxDP_of_profileKernel_of_calibration K q hq hκ hκ1 hε hδ hdist

/-- The same certificate with the calibrated radius kept as a free real `η`:
only the inequality `η ≤ dpCalibratedEta κ ε δ` is then needed. -/
theorem isApproxDP_countChannelRelease_of_le {κ ε δ η : ℝ}
    (K : ProfileKernel κ Ek (E m)) (q : Dataset X n → Ek) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdist : ∀ S T : Dataset X n, Adjacent S T → dist (q S) (q T) ≤ η)
    (hη : η ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP (countChannelRelease K q hq) ε δ :=
  isApproxDP_countChannelRelease K q hq hκ hκ1 hε hδ
    fun S T hST => (hdist S T hST).trans hη

/-- A constant (data-independent) mechanism is `(ε, δ)`-DP as soon as `ε ≥ 0`;
**no** hypothesis on `δ` is needed, because the two fibres of the kernel are the
same Dirac measure and `ofReal δ ≥ 0` for every real `δ`.  This is the fallback
branch of the sequence declaration below, and it mirrors the paper-layer
precedent `isApproxDP_deterministic_const`. -/
theorem isApproxDP_countChannelRelease_const (c : E m) {ε δ : ℝ} (hε : 0 ≤ ε) :
    IsApproxDP
      (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const) ε δ := by
  intro S T _ A hA
  have hS : (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const).kernel
      S A = Measure.dirac c A := by rw [Mechanism.deterministic_apply]
  have hT : (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const).kernel
      T A = Measure.dirac c A := by rw [Mechanism.deterministic_apply]
  rw [hS, hT]
  calc Measure.dirac c A = Measure.dirac c A * 1 := (mul_one _).symm
    _ ≤ Measure.dirac c A * approxDPFactor ε :=
        mul_le_mul_right (approxDPFactor_ge_one hε) _
    _ = approxDPFactor ε * Measure.dirac c A := mul_comm _ _
    _ ≤ approxDPFactor ε * Measure.dirac c A + approxDPDefect δ := le_add_right le_rfl

/-- **The full-sequence privacy declaration with constant fallback.**

Let `T` be the set of non-degenerate indices (in the manuscript
`T = {n : η_n ≠ 0}`) and `c` the fixed data-independent output used off `T`.
If at every `n ∈ T` the release mechanism `est n` is `(ε_n, δ_n)`-DP, then the
sequence “use `est n` on `T`, the constant output off `T`” is `(ε_n, δ_n)`-DP
at every `n`; this is the same case split as
`isApproxDP_estimatorSequence_constFallback`. -/
theorem isApproxDP_countChannelRelease_constFallback
    {ε δ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (T : Set ℕ) (c : E m) (est : ∀ n, Mechanism X (E m) n)
    (hmain : ∀ n, n ∈ T → IsApproxDP (est n) (ε n) (δ n)) :
    ∀ n, IsApproxDP
      (if n ∈ T then est n
        else Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const)
      (ε n) (δ n) := by
  classical
  intro n
  by_cases hn : n ∈ T
  · simpa only [ite_eq_left hn] using hmain n hn
  · simpa only [ite_eq_right hn] using isApproxDP_countChannelRelease_const c (hε n)

/-! ## Deterministic post-processing to the original scale

The manuscript's estimator is `ψ̂_n = ψ(θ₀) + σ_n Π_H(Z_n)`: the projection onto
the closed `W`-ball `𝓑_H` followed by an affine readout.  Both are
deterministic and measurable, so the budget survives by post-processing
(`IsApproxDP.postprocess`). -/

/-- The deterministic post-processing that turns the profile release `Z_n` into
the original-scale estimator `ψ(θ₀) + σ • proj(Z_n)`.  The map `proj` is the
manuscript's projection onto `𝓑_H`; it is kept abstract so that any measurable
projection may be used. -/
def countChannelEstimatorPostprocess (proj : E m → E m) (ψ₀ : E m) (σ : ℝ) :
    E m → E m :=
  fun z => ψ₀ + σ • proj z

/-- The estimator post-processing is measurable. -/
theorem measurable_countChannelEstimatorPostprocess (proj : E m → E m)
    (hproj : Measurable proj) (ψ₀ : E m) (σ : ℝ) :
    Measurable (countChannelEstimatorPostprocess proj ψ₀ σ) :=
  measurable_const.add ((measurable_const_smul σ).comp hproj)

/-- **The original-scale estimator is `(ε, δ)`-DP by post-processing.**

This is the manuscript's “This is exactly `(ε_n, δ_n)`-DP by post-processing”.
Only the privacy statement is concluded; no risk transfer and no loss
behaviour of the projection is asserted here. -/
theorem isApproxDP_countChannelRelease_postprocess {κ ε δ : ℝ}
    (K : ProfileKernel κ Ek (E m)) (q : Dataset X n → Ek) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdist : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (proj : E m → E m) (hproj : Measurable proj) (ψ₀ : E m) (σ : ℝ) :
    IsApproxDP
      ((countChannelRelease K q hq).postprocess
        (countChannelEstimatorPostprocess proj ψ₀ σ)
        (measurable_countChannelEstimatorPostprocess proj hproj ψ₀ σ))
      ε δ :=
  IsApproxDP.postprocess _
    (isApproxDP_countChannelRelease K q hq hκ hκ1 hε hδ hdist) _ _

/-- The same statement with the manuscript's loss-weighted radial clip
`weightedRadialClip W 0 ρ` in place of the abstract projection.  The projection
does not enter the privacy budget, so `ρ` is a free real; only the risk
statement is sensitive to its choice. -/
theorem isApproxDP_countChannelRelease_weightedRadialClip {κ ε δ : ℝ}
    (K : ProfileKernel κ Ek (E m)) (q : Dataset X n → Ek) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdist : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (W : E m →L[ℝ] E m) (ρ : ℝ) (ψ₀ : E m) (σ : ℝ) :
    IsApproxDP
      ((countChannelRelease K q hq).postprocess
        (countChannelEstimatorPostprocess (weightedRadialClip W 0 ρ) ψ₀ σ)
        (measurable_countChannelEstimatorPostprocess _
          (weightedRadialClip_measurable W 0 ρ) ψ₀ σ))
      ε δ :=
  isApproxDP_countChannelRelease_postprocess K q hq hκ hκ1 hε hδ hdist _
    (weightedRadialClip_measurable W 0 ρ) ψ₀ σ

end Abstract


section Privacy

variable [MeasurableSpace X] [Fintype X] [DecidableEq X] [MeasurableSingletonClass X]

/-- **The count channel release is `(ε, δ)`-DP at the exact calibration.**

The input `H_n = η (C_n - n π₀)` moves by exactly `|η|` under one replacement
(`dist_countChannelQuery_of_adjacent`), so it suffices that `|η|` is below the
calibrated radius `dpCalibratedEta κ ε δ` furnished by
`main-lem:ambient-finite-calibration`.  The `E_k` metric is
`CountChannelVector.dist_eq_halfL1`, so the halving is not absorbed into the
calibration. -/
theorem isApproxDP_countChannelRelease_countQuery {κ ε δ η : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (K : ProfileKernel κ (CountChannelVector X) (E m)) (π : X → ℝ)
    (hη : |η| ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP
      (countChannelRelease (n := n) K (countChannelQuery (n := n) η π)
        (measurable_countChannelQuery (n := n) η π))
      ε δ :=
  isApproxDP_countChannelRelease K (countChannelQuery η π)
    (measurable_countChannelQuery η π) hκ hκ1 hε hδ
    fun _ _ hST => (dist_countChannelQuery_of_adjacent η π hST).trans_le hη

/-- The count channel release with the manuscript's deterministic calibration
`η = dpCalibratedEta κ ε δ` itself, so that the calibrated radius is attained
rather than merely bounded. -/
theorem isApproxDP_countChannelRelease_calibratedQuery {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (K : ProfileKernel κ (CountChannelVector X) (E m)) (π : X → ℝ)
    (hη0 : 0 ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP
      (countChannelRelease (n := n) K
        (countChannelQuery (n := n) (dpCalibratedEta κ ε δ) π)
        (measurable_countChannelQuery (n := n) (dpCalibratedEta κ ε δ) π))
      ε δ :=
  isApproxDP_countChannelRelease_countQuery hκ hκ1 hε hδ K π
    (by rw [abs_of_nonneg hη0])

end Privacy

end FormalDP
end
