import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelReleaseRisk
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramTargetReconstruction
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / CountChannelReleaseRiskUniform

The **`H`-uniform** risk half of `lem:finite-window-count-transfer` (transition
regime `0 ≤ λ < ∞`), upgrading the per-`h` statement
`CountChannelReleaseRisk.countChannelRelease_projectedRisk_le_of_outputWeak` to
the uniform bound in `lem:finite-window-count-transfer`.

> For all sufficiently large `n`, the ball also contains `{w_n(h) : h ∈ H}`.
> […] Since `η_n/γ_n → 1`, the state convergence in
> `eq:multinomial-state-limit`, the profile TV modulus, and bounded convergence
> transfer the risk of the projected release to the Gaussian mixture
> **uniformly on `H`**.

The conclusion is literally the manuscript's estimate with `sup_{h∈H}` inside the
limit:

```
∀ ε > 0, ∀ᶠ n, ∀ h ∈ H,
  E_{θ₀+σₙh} ‖Π_H(Z_n) − w_n(h)‖²_W ≤ E ‖Π_H(Z) − J h‖²_W + ε,
```

`Z ∼ K_{√(1+λ)Bh + √λG_{π₀}}`.

## Where the uniformity comes from

Two *different* uniformities are exchanged with `n → ∞`, and they are supplied
by two *different* sources.

1. **Uniform output-law convergence (the limit exchange).**
   `Setup/DPCountStateLimit.lean` proves
   `countStateLaw_uniformLipschitzTest_of_local_alternative`, i.e. a true
   `TendstoUniformlyOn … atTop H` for the *input* family
   `countStateLaw (countStateLocalParameter q₀ √(dpSigmaSq n) h) q₀ (dpGamma n) n`.
   Its engine is the **quantitative equicontinuity modulus**
   `countStateLaw_integral_sub_le`,

   ```
   ‖∫ F dμ_{n,h} − ∫ F dμ_{n,h'}‖ ≤ 4 d K (τₙ σₙ) ‖h − h'‖,
   ```

   whose only `n`-dependence is through the product `τₙσₙ → L`; the transport to
   the *output* law of a `ProfileKernel` uses `ProfileKernel.boundedLipschitzLift`
   (`PrivateStatistics/Risk/CountProfile.lean`), which turns a bounded continuous
   output test into an input test that is Lipschitz with constant `2‖F‖e`.
   Section G derives the two output certificates for the actual categorical
   local alternatives. The general risk interface records them as
   `CountChannelReleaseUniformProjectedTestConvergence` (the projected-loss
   family form actually consumed) together with the two supplier-shaped
   interfaces `CountChannelReleaseUniformOutputTest` (fixed test, uniform in `h`)
   and `CountChannelReleaseUniformOutputEquicontinuity` (the modulus itself).
   The finite-`ε`-net squeeze that assembles them is
   `countState_tendstoUniformlyOn_of_isCompact_of_equicontinuous`, so the window
   hypothesis is `IsCompact H` — exactly as in the manuscript, where `H` is a
   compact window (compact ⇒ bounded is `countState_isBounded_of_isCompact`).
   That squeeze is *carried out here* in section F:
   `countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous`
   derives `CountChannelReleaseUniformProjectedTestConvergence` from the two
   supplier-shaped interfaces plus `IsCompact H` and the `h`-Lipschitz bound on
   `J`, with the same `ε`-net structure as the setup-layer lemma.

2. **Uniform normalized-target convergence (the target remainder).**
   The manuscript's last sentence — “Differentiability of `ψ` removes the
   remaining target remainder” — is delivered here *and proved*:
   `countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn` shows

   ```
   (σₙ)⁻¹ • (Ψ (θ₀ + σₙ • h) − Ψ θ₀)  ⟶  DΨ h   uniformly on H,
   ```

   from `HasFDerivAt Ψ DΨ θ₀`, `σₙ > 0`, `σₙ → 0` and a *bounded* window `H`.
   It is a direct application of the shared-library lemma
   `HasFDerivAt.fixedRadius_remainder` (`FormalDP/Analysis/Asymptotics.lean`),
   whose content is `HasFDerivAt` at a fixed radius: the little-`o` remainder is
   uniform once the window radius is fixed.  The companion
   `countChannelReleaseUniform_targetDeriv_lipschitz` records that the limiting
   derivative is Lipschitz on `H`, which is the input the net squeeze needs.
   The end-to-end corollary
   `countChannelReleaseUniform_projectedRisk_le_of_target_deriv` feeds this
   straight into the main theorem.

## Why `Π_H` is the radial clip

`Π_H = weightedRadialClip W θ₀ ρ`, exactly as in the per-`h` file.  The two
projection properties used are
`quadraticLoss_weightedRadialClip_le` (no loss increase at an in-ball target)
and `quadraticLoss_weightedRadialClip_bound` (loss bounded by `4ρ²`
*independently of `h`* — the uniformity constant of the projected loss).

## Scope of the concrete output suppliers

Section G proves the output-test and output-equicontinuity certificates for
`countStateLocalParameter q₀ σₙ h`, then consumes both in uniform projected risk
with a differentiable target. Parameter and action dimensions are independent;
finite zero-scale prefixes are allowed. The loss may be positive semidefinite.

Both the theoretical `γₙ` state and the actual `ηₙ = dpCalibratedEta κ εₙ δₙ`
state now have concrete uniform output and risk suppliers. The calibrated
versions derive the state variance and mean limits from the original budget
assumptions using `dpCalibratedEta_scale_limits`; no output limit is supplied.

Sections I–J transport the uniform tests through a fixed Lipschitz coordinate
map and instantiate the manuscript's exact zero-sum half-L¹ space. The restored
baseline coordinate makes the query equal to `ηₙ(Cₙ − nπ₀)` on every dataset,
and its adjacent distance is exactly `|ηₙ|`. The coordinate Lipschitz bound is
used only for convergence; it does not alter the privacy calibration.

`countStateCenteredEstimator` is the actual original-scale estimator. Its
privacy certificate and uniform `σₙ⁻²` risk bound use the same release and
postprocessing, including finite zero-budget prefixes, λ = 0 and κ endpoints.
A general differentiable cell-probability map and the fixed-window minimax
upper bound are assembled in `CountChannelModelRisk`. The expanding-window
slow-index schedule remains separate. The parameter chart in this file is canonical
categorical, with B equal to the identity in free coordinates.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-! ## A. The named uniformity interfaces -/

section Interfaces

/-- **Fixed-test uniform output convergence.**  For every bounded continuous
output test `F`, the integrals against the output laws `K_{P̄_{n,h}}` converge to
those against `K_{P̄_{∞,h}}` **uniformly in `h ∈ H`**.

This is the output-side counterpart of
`Setup.DPCountStateLimit.countStateUniformTestConvergence`; its supplier is
`countStateLaw_uniformLipschitzTest_of_local_alternative` composed with
`ProfileKernel.boundedLipschitzLift` (which turns the bounded continuous output
test into an input test that is Lipschitz with constant `2‖F‖e`). -/
def CountChannelReleaseUniformOutputTest {a : ℕ} {κ : ℝ}
    (K : ProfileKernel κ X (E p)) (H : Set (E a))
    (Pbar : ℕ → E a → ProbabilityMeasure X) (Plim : E a → ProbabilityMeasure X) : Prop :=
  ∀ F : E p →ᵇ ℝ,
    TendstoUniformlyOn
      (fun n (h : E a) =>
        ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)))
      (fun h =>
        ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)))
      atTop H

/-- **Eventual equicontinuity in `h`, uniformly in `n`, for bounded tests.**

The modulus is required to depend only on a sup-norm bound `C` of the test, which
is exactly the content of the quantitative estimate
`Setup.DPCountStateLimit.countStateLaw_integral_sub_le`,
`‖∫ F dμ_{n,h} − ∫ F dμ_{n,h'}‖ ≤ 4 d K (τₙσₙ) ‖h − h'‖`: for output tests the
transport `ProfileKernel.boundedLipschitzLift` bounds the Lipschitz constant of
`x ↦ ∫ z, F z ∂K.kernel x` by `2‖F‖e`, so a sup-norm bound `C` alone yields the
uniform modulus `4 d (2Ce) (τₙσₙ)`, and `τₙσₙ → L` makes it eventually a
constant.  This is the hypothesis that the finite-`ε`-net squeeze consumes. -/
def CountChannelReleaseUniformOutputEquicontinuity {a : ℕ} {κ : ℝ}
    (K : ProfileKernel κ X (E p)) (H : Set (E a))
    (Pbar : ℕ → E a → ProbabilityMeasure X) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    ∀ F : E p →ᵇ ℝ, (∀ z, |F z| ≤ C) → ∀ h ∈ H, ∀ h' ∈ H, dist h h' < δ →
      |(∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) -
        (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (Pbar n h') : Measure (E p)))| < e

/-- **The uniformity hypothesis actually consumed by the main theorem**: the
projected-loss family converges uniformly on `H`.

This is the family form of the limit exchange, i.e. the statement that
`sup_{h∈H}` and `n → ∞` commute *for the `h`-dependent loss test
`z ↦ ‖Π_H z − J h‖²_W`*.  It is supplied by
`CountChannelReleaseUniformOutputTest` together with
`CountChannelReleaseUniformOutputEquicontinuity` and `IsCompact H`
(the finite-`ε`-net squeeze), using the `h`-Lipschitz bound on `h ↦ J h`
(`countChannelReleaseUniform_targetDeriv_lipschitz`). -/
def CountChannelReleaseUniformProjectedTestConvergence {a : ℕ} {κ : ℝ}
    (K : ProfileKernel κ X (E p)) (H : Set (E a))
    (Pbar : ℕ → E a → ProbabilityMeasure X) (Plim : E a → ProbabilityMeasure X)
    (W : E p →L[ℝ] E p) (θ₀ : E p) (ρ : ℝ) (J : E a → E p) : Prop :=
  TendstoUniformlyOn
    (fun n (h : E a) =>
      ∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)))
    (fun h =>
      ∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)))
    atTop H

end Interfaces

/-! ## B. The target remainder: differentiability of `ψ` at `θ₀` -/

section TargetRemainder

/-- **Uniform normalized-target convergence at a compact/bounded window.**

If `Ψ` is differentiable at `θ₀` with derivative `DΨ`, `σₙ ≥ 0`, eventually
`σₙ > 0`, `σₙ → 0` and the window `H` is bounded, then the normalized targets
`σₙ⁻¹ • (Ψ (θ₀ + σₙ • h) − Ψ θ₀)` converge to `DΨ h` **uniformly on `H`**.

This is the manuscript's “differentiability of `ψ` removes the remaining target
remainder”, with `ψ` instantiated at the center `θ₀` and `σₙ = σ_n`
the local-alternative scale.  The analytic content is entirely
`HasFDerivAt.fixedRadius_remainder` (`FormalDP/Analysis/Asymptotics.lean`): a fixed
window radius turns the little-`o` differentiability remainder into an
`O(σₙ)` bound *at every point of the window simultaneously*. -/
theorem countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    {p m : ℕ} {Ψ : E p → E m} {θ₀ : E p} {DΨ : E p →L[ℝ] E m}
    (hΨ : HasFDerivAt Ψ DΨ θ₀) {σ : ℕ → ℝ} (hσnonneg : ∀ n, 0 ≤ σ n)
    (hσpos : ∀ᶠ n in atTop, 0 < σ n)
    (hσ : Tendsto σ atTop (𝓝 0)) {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    TendstoUniformlyOn
      (fun n (h : E p) => (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀))
      (fun h => DΨ h) atTop H := by
  obtain ⟨R, hR⟩ := hH
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have he2 : 0 < e / 2 := by linarith
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hrem := HasFDerivAt.fixedRadius_remainder hΨ σ hσnonneg hσ hR0 he2
  filter_upwards [hrem, hσpos] with n hn hnpos h hh
  have hnorm : ‖h‖ ≤ max R 0 := (hR h hh).trans (le_max_left _ _)
  have hkey : ‖Ψ (θ₀ + σ n • h) - Ψ θ₀ - σ n • DΨ h‖ ≤ (e / 2) * σ n := hn h hnorm
  have hσn : σ n ≠ 0 := hnpos.ne'
  have heq : (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀) - DΨ h =
      (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀ - σ n • DΨ h) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hσn, one_smul]
  -- `Metric.tendstoUniformlyOn_iff` orients the distance as `dist limit seq`, so
  -- the goal is `‖DΨ h − σₙ⁻¹ • (…)‖ < e`.
  have hflip : DΨ h - (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀) =
      -((σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀ - σ n • DΨ h)) := by
    rw [show DΨ h - (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀) =
        -((σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀) - DΨ h) by abel]
    rw [heq]
  rw [dist_eq_norm, hflip, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnpos)]
  calc (σ n)⁻¹ * ‖Ψ (θ₀ + σ n • h) - Ψ θ₀ - σ n • DΨ h‖
      ≤ (σ n)⁻¹ * ((e / 2) * σ n) :=
        mul_le_mul_of_nonneg_left hkey (inv_pos.mpr hnpos).le
    _ = e / 2 := by field_simp
    _ < e := by linarith

/-- The everywhere-positive scale version of the target remainder estimate. -/
theorem countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn
    {p m : ℕ} {Ψ : E p → E m} {θ₀ : E p} {DΨ : E p →L[ℝ] E m}
    (hΨ : HasFDerivAt Ψ DΨ θ₀) {σ : ℕ → ℝ} (hσpos : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop (𝓝 0)) {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    TendstoUniformlyOn
      (fun n (h : E p) => (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀))
      (fun h => DΨ h) atTop H :=
  countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    hΨ (fun n => (hσpos n).le) (Eventually.of_forall hσpos) hσ hH

/-- The limiting derivative `h ↦ DΨ h` is Lipschitz on the whole parameter space,
with constant `√‖W‖ · ‖DΨ‖` in the `W`-weighted norm.  This is the input the
finite-`ε`-net squeeze needs in order to compare the `h`-dependent loss tests. -/
theorem countChannelReleaseUniform_targetDeriv_lipschitz {p m : ℕ}
    (W : E m →L[ℝ] E m) (DΨ : E p →L[ℝ] E m) (h h' : E p) :
    weightedNorm W (DΨ h - DΨ h') ≤ Real.sqrt ‖W‖ * ‖DΨ‖ * dist h h' := by
  have h3 : ‖DΨ (h - h')‖ ≤ ‖DΨ‖ * ‖h - h'‖ := DΨ.le_opNorm _
  rw [map_sub] at h3
  rw [dist_eq_norm]
  calc weightedNorm W (DΨ h - DΨ h') ≤ Real.sqrt ‖W‖ * ‖DΨ h - DΨ h'‖ :=
        weightedNorm_le_opNorm W _
    _ ≤ Real.sqrt ‖W‖ * (‖DΨ‖ * ‖h - h'‖) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = Real.sqrt ‖W‖ * ‖DΨ‖ * ‖h - h'‖ := by ring

/-- **Uniform vanishing of `‖wₙ(h) − J h‖_W`.**  The weighted norm of the
normalized target remainder converges to `0` uniformly on `H`, i.e.
`∀ ε > 0, ∀ᶠ n, ∀ h ∈ H, ‖wₙ(h) − J h‖_W < ε`.  This is the exact uniformity
shape consumed by the main theorem and by the ball-containment lemma
`eventually_weightedNorm_le_of_uniform_margin`. -/
theorem countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero {a p : ℕ}
    (W : E p →L[ℝ] E p) {w : ℕ → E a → E p} {J : E a → E p} {H : Set (E a)}
    (hw : TendstoUniformlyOn w J atTop H) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ h ∈ H, weightedNorm W (w n h - J h) < e := by
  have hc : 0 < Real.sqrt ‖W‖ + 1 := by positivity
  have h := (Metric.tendstoUniformlyOn_iff.mp hw) (e / (Real.sqrt ‖W‖ + 1))
    (div_pos he hc)
  filter_upwards [h] with n hn h hh
  have hwd : dist (w n h) (J h) < e / (Real.sqrt ‖W‖ + 1) := by
    rw [dist_comm]
    exact hn h hh
  have h1 : weightedNorm W (w n h - J h) ≤ Real.sqrt ‖W‖ * dist (w n h) (J h) := by
    rw [dist_eq_norm]
    exact weightedNorm_le_opNorm W _
  have h2 : Real.sqrt ‖W‖ * dist (w n h) (J h) ≤
      (Real.sqrt ‖W‖ + 1) * dist (w n h) (J h) :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have h3 : (Real.sqrt ‖W‖ + 1) * dist (w n h) (J h) <
      (Real.sqrt ‖W‖ + 1) * (e / (Real.sqrt ‖W‖ + 1)) :=
    mul_lt_mul_of_pos_left hwd hc
  have h4 : (Real.sqrt ‖W‖ + 1) * (e / (Real.sqrt ‖W‖ + 1)) = e := by
    rw [mul_comm]
    exact div_mul_cancel₀ e hc.ne'
  linarith

end TargetRemainder

/-! ## C. The projected loss as a bounded continuous test -/

section LossTest

/-- The projected loss `z ↦ ⟪Π_H z − J, W (Π_H z − J)⟫` is nonnegative and
uniformly bounded by `4ρ²` as soon as the target `J` lies in the closed
`W`-ball of radius `ρ`. -/
theorem countChannelReleaseUniform_projectedLoss_nonneg_le {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ J : E p) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hJ : weightedNorm W (J - θ₀) ≤ ρ) (z : E p) :
    0 ≤ ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ ∧
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ ≤ 4 * ρ ^ 2 := by
  refine ⟨hW.2 _, ?_⟩
  have hb := quadraticLoss_weightedRadialClip_bound W hW θ₀ ρ hρ J hJ z
  have h1 : (quadraticLoss W J (weightedRadialClip W θ₀ ρ z)).toReal =
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ :=
    quadraticLoss_toReal W hW J (weightedRadialClip W θ₀ ρ z)
  rw [← h1]
  calc (quadraticLoss W J (weightedRadialClip W θ₀ ρ z)).toReal
      ≤ (ENNReal.ofReal (4 * ρ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    _ = 4 * ρ ^ 2 := ENNReal.toReal_ofReal (by positivity)

/-- Continuity of the projected loss readout `z ↦ ⟪Π_H z − J, W (Π_H z − J)⟫`
at positive radius. -/
theorem countChannelReleaseUniform_projectedInner_continuous {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E p) :
    Continuous (fun z : E p =>
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫) := by
  have hf : Continuous
      (fun z : E p => weightedNorm W (weightedRadialClip W θ₀ ρ z - J)) :=
    (weightedNorm_continuous W).comp
      ((continuous_weightedRadialClip W θ₀ hρ).sub continuous_const)
  have h : (fun z : E p =>
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫) =
      fun z : E p => weightedNorm W (weightedRadialClip W θ₀ ρ z - J) *
        weightedNorm W (weightedRadialClip W θ₀ ρ z - J) := by
    funext z
    rw [← weightedNorm_sq W hW (weightedRadialClip W θ₀ ρ z - J), pow_two]
  rw [h]
  exact hf.mul hf

/-- The projected loss of an in-ball target, as a bounded continuous test.  The
uniform bound `4ρ²` is the same for every target in the ball, which is what makes
the projected loss a *uniformly bounded* test family. -/
noncomputable def countChannelReleaseUniform_projectedLossBCF {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E p) (hJ : weightedNorm W (J - θ₀) ≤ ρ) : E p →ᵇ ℝ :=
  BoundedContinuousFunction.mk
    (ContinuousMap.mk
      (fun z : E p =>
        ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫)
      (countChannelReleaseUniform_projectedInner_continuous W hW θ₀ hρ J))
    ⟨4 * ρ ^ 2, by
      intro x y
      obtain ⟨hx0, hx2⟩ := countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀ J hρ.le hJ x
      obtain ⟨hy0, hy2⟩ := countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀ J hρ.le hJ y
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith⟩

@[simp] theorem countChannelReleaseUniform_projectedLossBCF_apply {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E p) (hJ : weightedNorm W (J - θ₀) ≤ ρ) (z : E p) :
    (countChannelReleaseUniform_projectedLossBCF W hW θ₀ hρ J hJ : E p → ℝ) z =
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ := rfl

/-- **Uniform test comparison in `h`.**  For two targets `J h`, `J h'` in the
ball, the two projected loss tests differ pointwise by at most
`CJ (4ρ + CJ) · dist h h'`, with a constant that is independent of `z` *and* of
`h, h'`.  This is `abs_projectedInner_sub_le` (`CountChannelReleaseRisk.lean`)
with the `h`-Lipschitz bound on `J` substituted in; it is the estimate that makes
the `h`-dependent test family uniformly equicontinuous in `h`. -/
theorem countChannelReleaseUniform_projectedInner_testCompare {a p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (J : E a → E p) {CJ : ℝ} (hCJ : 0 ≤ CJ) {h h' : E a}
    (hJlip : weightedNorm W (J h - J h') ≤ CJ * dist h h')
    (hJball : weightedNorm W (J h - θ₀) ≤ ρ)
    (hJball' : weightedNorm W (J h' - θ₀) ≤ ρ)
    (hd : dist h h' ≤ 1) (z : E p) :
    |⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ -
      ⟪weightedRadialClip W θ₀ ρ z - J h', W (weightedRadialClip W θ₀ ρ z - J h')⟫| ≤
      (CJ * (4 * ρ + CJ)) * dist h h' := by
  have hmain := abs_projectedInner_sub_le W hW θ₀ hρ (J h) (J h') z hJball hJball'
  have htCJ : weightedNorm W (J h - J h') ≤ CJ :=
    hJlip.trans (mul_le_of_le_one_right hCJ hd)
  calc |⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ -
        ⟪weightedRadialClip W θ₀ ρ z - J h', W (weightedRadialClip W θ₀ ρ z - J h')⟫|
      ≤ weightedNorm W (J h - J h') * (4 * ρ + weightedNorm W (J h - J h')) := hmain
    _ ≤ (CJ * dist h h') * (4 * ρ + CJ) := by
        refine mul_le_mul hJlip (by linarith)
          (by linarith [weightedNorm_nonneg W (J h - J h')]) (mul_nonneg hCJ dist_nonneg)
    _ = (CJ * (4 * ρ + CJ)) * dist h h' := by ring

end LossTest

/-! ## D. The `H`-uniform risk transfer -/

section Main

/-- **Main theorem: the projected release transfers to the Gaussian mixture
uniformly on `H`.**

Consumes the uniform-in-`h` projected-loss convergence (supplied by
`CountChannelReleaseUniformProjectedTestConvergence`, i.e. by the fixed-test
uniform output convergence plus the equicontinuity modulus, see the module
docstring), the uniform normalized-target convergence `wₙ(h) → J h`, and the
ball-membership of both the limiting and the varying targets.  It concludes the
manuscript's uniform estimate: for every `ε > 0`, eventually for **all** `h ∈ H`

`E ‖Π_H(Z_n) − w_n(h)‖²_W ≤ E ‖Π_H(Z) − J h‖²_W + ε`.

The proof is the per-`h` bookkeeping of “projection does not increase loss and
makes it bounded” with every step uniform in `h`:

* the projected loss is bounded by `4ρ²` uniformly in `h`
  (`countChannelReleaseUniform_projectedLossBCF`), hence a legitimate test;
* the target replacement `w_n(h) ↦ J h` costs `ε/2` uniformly in `h`, because
  `‖w_n(h) − J h‖_W → 0` uniformly (`hwnBall` + `hwUnif`);
* the limit exchange costs `ε/2` uniformly in `h`, by hypothesis `hLoss`. -/
theorem countChannelReleaseUniform_projectedRisk_le {a : ℕ} {κ : ℝ}
    (K : ProfileKernel κ X (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    {H : Set (E a)}
    (Pbar : ℕ → E a → ProbabilityMeasure X) (Plim : E a → ProbabilityMeasure X)
    (w : ℕ → E a → E p) (J : E a → E p)
    (hLoss : CountChannelReleaseUniformProjectedTestConvergence K H Pbar Plim W θ₀ ρ J)
    (hwUnif : TendstoUniformlyOn w J atTop H)
    (hJball : ∀ h ∈ H, weightedNorm W (J h - θ₀) ≤ ρ)
    (hwnBall : ∀ᶠ n in atTop, ∀ h ∈ H, weightedNorm W (w n h - θ₀) ≤ ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K (Pbar n h)
          (fun z => quadraticLoss W (w n h) (weightedRadialClip W θ₀ ρ z)) ≤
        profileRisk K (Plim h)
            (fun z => quadraticLoss W (J h) (weightedRadialClip W θ₀ ρ z)) +
          ENNReal.ofReal ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hεsplit : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε2.le hε2.le]
    ring_nf
  -- Uniform target tolerance: `η (4ρ + η) ≤ ε / 2`.
  set η : ℝ := min 1 ((ε / 2) / (4 * ρ + 1)) with hη
  have hηpos : 0 < η := lt_min zero_lt_one (div_pos hε2 (by linarith))
  have hηle1 : η ≤ 1 := min_le_left _ _
  have hηle : η * (4 * ρ + 1) ≤ ε / 2 := by
    have h1 : η ≤ (ε / 2) / (4 * ρ + 1) := min_le_right _ _
    have hpos : 0 < 4 * ρ + 1 := by linarith
    calc η * (4 * ρ + 1) ≤ ((ε / 2) / (4 * ρ + 1)) * (4 * ρ + 1) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) (ne_of_gt hpos)
  have hwNorm : ∀ᶠ n in atTop, ∀ h ∈ H, weightedNorm W (w n h - J h) ≤ η :=
    (countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero W hwUnif hηpos).mono
      (fun n hn h hh => (hn h hh).le)
  -- (1) Uniform target replacement.
  have hpoint : ∀ᶠ n in atTop, ∀ h ∈ H, ∀ z : E p,
      |⟪weightedRadialClip W θ₀ ρ z - w n h, W (weightedRadialClip W θ₀ ρ z - w n h)⟫ -
        ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫| ≤
        ε / 2 := by
    filter_upwards [hwnBall, hwNorm] with n hnb hnw h hh z
    have hb := abs_projectedInner_sub_le W hW θ₀ hρ.le (w n h) (J h) z (hnb h hh) (hJball h hh)
    have hE0 : 0 ≤ weightedNorm W (w n h - J h) := weightedNorm_nonneg W _
    have hstep : weightedNorm W (w n h - J h) * (4 * ρ + weightedNorm W (w n h - J h)) ≤
        ε / 2 := by
      calc weightedNorm W (w n h - J h) * (4 * ρ + weightedNorm W (w n h - J h))
          ≤ weightedNorm W (w n h - J h) * (4 * ρ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hnw h hh, hηle1]) hE0
        _ ≤ η * (4 * ρ + 1) := mul_le_mul_of_nonneg_right (hnw h hh) (by linarith)
        _ ≤ ε / 2 := hηle
    exact hb.trans hstep
  -- (2) Uniform limit exchange.
  have hlim : ∀ᶠ n in atTop, ∀ h ∈ H,
      (∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) ≤
      (∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) + ε / 2 := by
    have h := (Metric.tendstoUniformlyOn_iff.mp hLoss) (ε / 2) hε2
    filter_upwards [h] with n hn h hh
    have hdist : dist (∫ z,
          ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
          ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)))
        (∫ z,
          ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
          ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) < ε / 2 := by
      rw [dist_comm]
      exact hn h hh
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  filter_upwards [hpoint, hlim] with n hcl hle
  intro h hh
  -- The limiting projected loss, its continuity, nonnegativity and uniform bound.
  have hLcont := countChannelReleaseUniform_projectedInner_continuous W hW θ₀ hρ (J h)
  have hLnonneg : ∀ z : E p,
      0 ≤ ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ :=
    fun z => hW.2 _
  have hLle : ∀ z : E p,
      ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ ≤
        4 * ρ ^ 2 :=
    fun z => (countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀ (J h) hρ.le
      (hJball h hh) z).2
  have hLmeas : Measurable (fun z : E p =>
      ENNReal.ofReal ⟪weightedRadialClip W θ₀ ρ z - J h,
        W (weightedRadialClip W θ₀ ρ z - J h)⟫) :=
    (ENNReal.continuous_ofReal.comp hLcont).measurable
  have hconvN : (∫⁻ z, ENNReal.ofReal
        ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) =
      ENNReal.ofReal (∫ z,
        ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) :=
    (ofReal_integral_eq_lintegral_ofReal
      ⟨hLcont.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hLnonneg z)]
          exact hLle z)⟩
      (Filter.Eventually.of_forall hLnonneg)).symm
  have hconvL : (∫⁻ z, ENNReal.ofReal
        ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) =
      ENNReal.ofReal (∫ z,
        ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
        ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) :=
    (ofReal_integral_eq_lintegral_ofReal
      ⟨hLcont.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hLnonneg z)]
          exact hLle z)⟩
      (Filter.Eventually.of_forall hLnonneg)).symm
  calc profileRisk K (Pbar n h)
        (fun z => quadraticLoss W (w n h) (weightedRadialClip W θ₀ ρ z))
      = ∫⁻ z, ENNReal.ofReal
          ⟪weightedRadialClip W θ₀ ρ z - w n h, W (weightedRadialClip W θ₀ ρ z - w n h)⟫
          ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)) := by
        rw [profileRisk_eq_bind K (Pbar n h : Measure X)
          (fun z => quadraticLoss W (w n h) (weightedRadialClip W θ₀ ρ z))
          ((measurable_quadraticLoss W (w n h)).comp
            (weightedRadialClip_measurable W θ₀ ρ))]
        rfl
    _ ≤ ∫⁻ z, (ENNReal.ofReal
          ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ +
          ENNReal.ofReal (ε / 2)) ∂
          (profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)) := by
        apply lintegral_mono
        intro z
        have hsub : ⟪weightedRadialClip W θ₀ ρ z - w n h,
            W (weightedRadialClip W θ₀ ρ z - w n h)⟫ ≤
            ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ +
              ε / 2 := by
          have h1 : ⟪weightedRadialClip W θ₀ ρ z - w n h,
              W (weightedRadialClip W θ₀ ρ z - w n h)⟫ -
              ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ ≤
              |⟪weightedRadialClip W θ₀ ρ z - w n h,
                W (weightedRadialClip W θ₀ ρ z - w n h)⟫ -
              ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫| :=
            le_abs_self _
          linarith [hcl h hh z]
        calc ENNReal.ofReal
              ⟪weightedRadialClip W θ₀ ρ z - w n h, W (weightedRadialClip W θ₀ ρ z - w n h)⟫
            ≤ ENNReal.ofReal
                (⟪weightedRadialClip W θ₀ ρ z - J h,
                    W (weightedRadialClip W θ₀ ρ z - J h)⟫ + ε / 2) :=
              ENNReal.ofReal_le_ofReal hsub
          _ = ENNReal.ofReal
                ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ +
                ENNReal.ofReal (ε / 2) := ENNReal.ofReal_add (hLnonneg z) hε2.le
    _ = (∫⁻ z, ENNReal.ofReal
          ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ ∂
          (profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) +
          ENNReal.ofReal (ε / 2) := by
        rw [lintegral_add_left hLmeas, lintegral_const, measure_univ, mul_one]
    _ ≤ (∫⁻ z, ENNReal.ofReal
          ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫ ∂
          (profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) +
          ENNReal.ofReal ε := by
        rw [hconvN, hconvL]
        have h1 : ENNReal.ofReal (∫ z,
              ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
              ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) ≤
            ENNReal.ofReal (∫ z,
              ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
              ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) +
              ENNReal.ofReal (ε / 2) :=
          (ENNReal.ofReal_le_ofReal (hle h hh)).trans ENNReal.ofReal_add_le
        calc ENNReal.ofReal (∫ z,
                ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
                ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p))) +
              ENNReal.ofReal (ε / 2)
            ≤ (ENNReal.ofReal (∫ z,
                  ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
                  ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) +
                ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
              add_le_add h1 le_rfl
          _ = ENNReal.ofReal (∫ z,
                  ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
                  ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p))) +
                ENNReal.ofReal ε := by
              rw [add_assoc, hεsplit]
    _ = profileRisk K (Plim h)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W θ₀ ρ z)) +
          ENNReal.ofReal ε := by
        have hP : profileRisk K (Plim h)
            (fun z => quadraticLoss W (J h) (weightedRadialClip W θ₀ ρ z)) =
            ∫⁻ z, ENNReal.ofReal
              ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫
              ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)) := by
          rw [profileRisk_eq_bind K (Plim h : Measure X)
            (fun z => quadraticLoss W (J h) (weightedRadialClip W θ₀ ρ z))
            ((measurable_quadraticLoss W (J h)).comp (weightedRadialClip_measurable W θ₀ ρ))]
          simp only [quadraticLoss, profileKernelOutputProbabilityMeasure_coe]
        rw [hP]

end Main

/-! ## E. End-to-end: differentiability of `ψ` at `θ₀` discharges the uniformity

The main theorem above takes the uniform normalized-target convergence
`wₙ(h) → J h` as a hypothesis.  Section B *proves* it from
`HasFDerivAt Ψ DΨ θ₀`; this section composes the two so that the only remaining
named input is the uniform *output-law* convergence. -/

section EndToEnd

/-- **Manuscript shape with the target remainder discharged.**

Specializes the main theorem to the manuscript's estimator
`Z_n ↦ σ_n⁻¹ • (ψ(θ₀ + σ_n • h) − ψ(θ₀))` and its first-order limit
`h ↦ Dψ(θ₀)[h]`, using `countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn`
for the target half.  `J` is definitionally `fun h => DΨ h`; the hypotheses are
the residual ball conditions and the uniform output-law convergence. -/
theorem countChannelReleaseUniform_projectedRisk_le_of_target_deriv {κ : ℝ}
    {p : ℕ} (K : ProfileKernel κ X (E p))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    {H : Set (E p)} (hHb : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (Pbar : ℕ → E p → ProbabilityMeasure X) (Plim : E p → ProbabilityMeasure X)
    (Ψ : E p → E p) (DΨ : E p →L[ℝ] E p) (hΨ : HasFDerivAt Ψ DΨ θ₀)
    (σ : ℕ → ℝ) (hσpos : ∀ n, 0 < σ n) (hσ : Tendsto σ atTop (𝓝 0))
    (hLoss : CountChannelReleaseUniformProjectedTestConvergence K H Pbar Plim W θ₀ ρ
      (fun h => DΨ h))
    (hJball : ∀ h ∈ H, weightedNorm W (DΨ h - θ₀) ≤ ρ)
    (hwnBall : ∀ᶠ n in atTop, ∀ h ∈ H,
      weightedNorm W ((σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀) - θ₀) ≤ ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K (Pbar n h)
          (fun z => quadraticLoss W ((σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀))
            (weightedRadialClip W θ₀ ρ z)) ≤
        profileRisk K (Plim h)
            (fun z => quadraticLoss W (DΨ h) (weightedRadialClip W θ₀ ρ z)) +
          ENNReal.ofReal ε :=
  countChannelReleaseUniform_projectedRisk_le K W hW θ₀ hρ Pbar Plim
    (fun n h => (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀)) (fun h => DΨ h) hLoss
    (countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn hΨ hσpos hσ hHb)
    hJball hwnBall

end EndToEnd

/-! ## F. Reducing the uniformity hypothesis to the two supplier-shaped inputs

Section D took the uniform convergence of the projected-loss family as a named
hypothesis.  Here it is *derived* from the two interfaces of section A:

* `CountChannelReleaseUniformOutputTest` — fixed-test uniform output convergence
  (the transported form of
  `Setup.DPCountStateLimit.countStateLaw_uniformLipschitzTest_of_local_alternative`);
* `CountChannelReleaseUniformOutputEquicontinuity` — the eventual `h`-modulus,
  i.e. exactly the quantitative estimate `countStateLaw_integral_sub_le`
  (`4 d K (τₙσₙ)`, `τₙσₙ → L`) in sup-norm-uniform form;

on a compact window (`IsCompact H`, the manuscript's window), together with the
`h`-Lipschitz bound on the target map `J` supplied for `J = DΨ` by
`countChannelReleaseUniform_targetDeriv_lipschitz`.

The proof is the `ε`-net squeeze, with the *same* structure as
`Setup.DPCountStateLimit.countState_tendstoUniformlyOn_of_isCompact_of_equicontinuous`:
a finite net of `H` reduces the `h`-dependent losses to finitely many fixed tests
(handled by `hTest`), and the equicontinuity modulus absorbs the off-net points.
This is the step where `sup_{h∈H}` and `n → ∞` are exchanged. -/

section NetSqueeze

/-- **Difference of two probability integrals under a uniform pointwise bound.**
If `‖f z − g z‖ ≤ C` everywhere then `|∫ f ∂μ − ∫ g ∂μ| ≤ C`. -/
theorem countChannelReleaseUniform_abs_integral_sub_le_of_norm_le {p : ℕ}
    {μ : Measure (E p)} [IsProbabilityMeasure μ] {f g : E p → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {C : ℝ}
    (h : ∀ z, ‖f z - g z‖ ≤ C) :
    |(∫ z, f z ∂μ) - (∫ z, g z ∂μ)| ≤ C := by
  have h1 : (∫ z, (f z - g z) ∂μ) = (∫ z, f z ∂μ) - (∫ z, g z ∂μ) := integral_sub hf hg
  rw [← h1, ← Real.norm_eq_abs]
  have h2 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f z - g z)
    (Filter.Eventually.of_forall h)
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h2

/-- The projected loss at an **arbitrary** target, with the target clipped as
well.  Unlike `countChannelReleaseUniform_projectedLossBCF` this needs no ball
hypothesis, so it can be instantiated at a net centre without carrying a
membership proof inside the term; when the target does lie in the ball the two
agree (`countChannelReleaseUniform_projectedLossBCFAny_congr`). -/
noncomputable def countChannelReleaseUniform_projectedLossBCFAny {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E p) : E p →ᵇ ℝ :=
  BoundedContinuousFunction.mk
    (ContinuousMap.mk
      (fun z : E p =>
        ⟪weightedRadialClip W θ₀ ρ z - weightedRadialClip W θ₀ ρ J,
          W (weightedRadialClip W θ₀ ρ z - weightedRadialClip W θ₀ ρ J)⟫)
      (countChannelReleaseUniform_projectedInner_continuous W hW θ₀ hρ
        (weightedRadialClip W θ₀ ρ J)))
    ⟨4 * ρ ^ 2, by
      intro x y
      obtain ⟨hx0, hx2⟩ := countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀
        (weightedRadialClip W θ₀ ρ J) hρ.le (weightedRadialClip_radius W hW θ₀ ρ hρ.le J) x
      obtain ⟨hy0, hy2⟩ := countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀
        (weightedRadialClip W θ₀ ρ J) hρ.le (weightedRadialClip_radius W hW θ₀ ρ hρ.le J) y
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith⟩

@[simp] theorem countChannelReleaseUniform_projectedLossBCFAny_apply {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E p) (z : E p) :
    (countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ J : E p → ℝ) z =
      ⟪weightedRadialClip W θ₀ ρ z - weightedRadialClip W θ₀ ρ J,
        W (weightedRadialClip W θ₀ ρ z - weightedRadialClip W θ₀ ρ J)⟫ := rfl

/-- An in-ball target is fixed by the radial clip. -/
theorem countChannelReleaseUniform_weightedRadialClip_eq_self {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ J : E p) {ρ : ℝ}
    (hJ : weightedNorm W (J - θ₀) ≤ ρ) :
    weightedRadialClip W θ₀ ρ J = J := by
  unfold weightedRadialClip radialClipFactor
  rw [if_pos hJ, one_smul]
  abel

/-- On an in-ball target the “any target” test is literally the projected loss
at that target. -/
theorem countChannelReleaseUniform_projectedLossBCFAny_congr {p : ℕ}
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ J : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (hJ : weightedNorm W (J - θ₀) ≤ ρ) (z : E p) :
    (countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ J : E p → ℝ) z =
      ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ := by
  rw [countChannelReleaseUniform_projectedLossBCFAny_apply,
    countChannelReleaseUniform_weightedRadialClip_eq_self W hW θ₀ J hJ]

/-- **The finite-`ε`-net squeeze.**  Fixed-test uniform convergence plus the
eventual `h`-equicontinuity modulus, on a compact window, give uniform
convergence of the whole `h`-dependent projected-loss family — i.e. they discharge
`CountChannelReleaseUniformProjectedTestConvergence`.

The three tolerance pieces are: the two *test comparisons*
`h ↦ ‖Π_H z − J h‖²_W` between an off-net point and its net centre (cost
`CT · dist h (g y) ≤ e/8` each, from
`countChannelReleaseUniform_projectedInner_testCompare`), the net-centre
convergence (cost `< e/4`, from `hTest`), and the *law* equicontinuity at the net
centre (cost `< e/4` on the `n`-side from `hEqui`, transported to the limit by
`le_of_tendsto`).  Sum: `< e/8 + e/4 + e/4 + e/4 + e/8 = e`. -/
theorem countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous
    {a : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    {H : Set (E a)} (hHc : IsCompact H)
    (Pbar : ℕ → E a → ProbabilityMeasure X) (Plim : E a → ProbabilityMeasure X)
    (hTest : CountChannelReleaseUniformOutputTest K H Pbar Plim)
    (hEqui : CountChannelReleaseUniformOutputEquicontinuity K H Pbar)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ} (hρ : 0 < ρ)
    (J : E a → E p) (hJball : ∀ h ∈ H, weightedNorm W (J h - θ₀) ≤ ρ)
    {CJ : ℝ} (hCJ : 0 ≤ CJ)
    (hJlip : ∀ h ∈ H, ∀ h' ∈ H, weightedNorm W (J h - J h') ≤ CJ * dist h h') :
    CountChannelReleaseUniformProjectedTestConvergence K H Pbar Plim W θ₀ ρ J := by
  classical
  rw [CountChannelReleaseUniformProjectedTestConvergence, Metric.tendstoUniformlyOn_iff]
  intro e he
  have hρ0 : 0 ≤ ρ := hρ.le
  set CT : ℝ := CJ * (4 * ρ + CJ) with hCT
  have hCT0 : 0 ≤ CT := mul_nonneg hCJ (by linarith)
  have h4ρ2 : 0 ≤ 4 * ρ ^ 2 := by positivity
  -- (i) equicontinuity radius
  obtain ⟨δeq, hδeqpos, heq⟩ := hEqui (4 * ρ ^ 2) h4ρ2 (e / 4) (by linarith)
  -- (ii) test-comparison radius
  set δt : ℝ := min 1 (e / (8 * (CT + 1))) with hδt
  have hδtpos : 0 < δt := lt_min zero_lt_one (div_pos he (by linarith))
  have hδtle1 : δt ≤ 1 := min_le_left _ _
  have hCTδt : CT * δt ≤ e / 8 := by
    have h1 : δt ≤ e / (8 * (CT + 1)) := min_le_right _ _
    have h2 : (0 : ℝ) < 8 * (CT + 1) := by linarith
    have h3 : CT * (e / (8 * (CT + 1))) = (CT / (CT + 1)) * (e / 8) := by
      field_simp
    calc CT * δt ≤ CT * (e / (8 * (CT + 1))) := mul_le_mul_of_nonneg_left h1 hCT0
      _ = (CT / (CT + 1)) * (e / 8) := h3
      _ ≤ 1 * (e / 8) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [div_le_one (by linarith)]
          linarith
      _ = e / 8 := one_mul _
  -- (iii) the finite net
  set ν : ℝ := min δt δeq / 2 with hν
  have hνpos : 0 < ν := by
    rw [hν]
    exact div_pos (lt_min hδtpos hδeqpos) (by norm_num)
  obtain ⟨t, htfin, htcover⟩ := Metric.totallyBounded_iff.mp hHc.totallyBounded ν hνpos
  set S : Finset (E a) := htfin.toFinset.filter (fun y => ∃ x ∈ H, dist x y < ν) with hS
  set g : E a → E a := fun y => if h : ∃ x ∈ H, dist x y < ν then h.choose else y with hg
  have hSsub : ∀ y ∈ S, ∃ x ∈ H, dist x y < ν := fun y hy => (Finset.mem_filter.mp hy).2
  have hgH : ∀ y ∈ S, g y ∈ H := by
    intro y hy
    have h := hSsub y hy
    simp only [hg, dif_pos h]
    exact h.choose_spec.1
  have hgd : ∀ y ∈ S, dist (g y) y < ν := by
    intro y hy
    have h := hSsub y hy
    simp only [hg, dif_pos h]
    exact h.choose_spec.2
  -- (iv) fixed-test convergence at the net centres
  have hev1 : ∀ᶠ n in atTop, ∀ y ∈ S,
      dist (∫ z, (countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ (J (g y)) :
              E p → ℝ) z
            ∂(profileKernelOutputProbabilityMeasure K (Plim (g y)) : Measure (E p)))
           (∫ z, (countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ (J (g y)) :
              E p → ℝ) z
            ∂(profileKernelOutputProbabilityMeasure K (Pbar n (g y)) : Measure (E p))) < e / 4 := by
    rw [Filter.eventually_all_finset]
    intro y hy
    exact ((Metric.tendstoUniformlyOn_iff.mp
      (hTest (countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ (J (g y)))))
      (e / 4) (by linarith)).mono fun n hn => hn (g y) (hgH y hy)
  filter_upwards [hev1, heq] with n hn1 hneq
  intro h hh
  -- the net centre of `h`
  have hcover : h ∈ ⋃ y ∈ t, Metric.ball y ν := htcover hh
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcover
  obtain ⟨y, hyt, hxy⟩ := hcover
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨htfin.mem_toFinset.mpr hyt, h, hh, hxy⟩
  -- the net radius is half the minimum, so the off-net point is within the
  -- *full* minimum of the two thresholds
  have hgyν : dist h (g y) < min δt δeq := by
    have h1 : dist h (g y) ≤ dist h y + dist y (g y) := dist_triangle _ _ _
    have h3 : dist (g y) y < ν := hgd y hyS
    have h4 : dist y (g y) = dist (g y) y := dist_comm y (g y)
    linarith [h1, hxy, h3, h4, hν]
  have hgy_t : dist h (g y) < δt := hgyν.trans_le (min_le_left _ _)
  have hgy_e : dist h (g y) < δeq := hgyν.trans_le (min_le_right _ _)
  have hgy_flip : dist (g y) h < δeq := by
    rw [dist_comm]
    exact hgy_e
  -- the two tests as bounded continuous functions
  set Fy : E p →ᵇ ℝ :=
    countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ (J (g y)) with hFy
  set Fh : E p →ᵇ ℝ :=
    countChannelReleaseUniform_projectedLossBCFAny W hW θ₀ hρ (J h) with hFh
  have hFy_congr : ∀ z : E p, (Fy : E p → ℝ) z =
      ⟪weightedRadialClip W θ₀ ρ z - J (g y),
        W (weightedRadialClip W θ₀ ρ z - J (g y))⟫ :=
    fun z => countChannelReleaseUniform_projectedLossBCFAny_congr W hW θ₀ (J (g y)) hρ
      (hJball (g y) (hgH y hyS)) z
  have hFh_congr : ∀ z : E p, (Fh : E p → ℝ) z =
      ⟪weightedRadialClip W θ₀ ρ z - J h,
        W (weightedRadialClip W θ₀ ρ z - J h)⟫ :=
    fun z => countChannelReleaseUniform_projectedLossBCFAny_congr W hW θ₀ (J h) hρ
      (hJball h hh) z
  have hFy_bd : ∀ z : E p, |(Fy : E p → ℝ) z| ≤ 4 * ρ ^ 2 := by
    intro z
    rw [hFy_congr z, abs_of_nonneg (hW.2 _)]
    exact (countChannelReleaseUniform_projectedLoss_nonneg_le W hW θ₀ (J (g y)) hρ0
      (hJball (g y) (hgH y hyS)) z).2
  -- (v) the test comparison, off-net point against net centre
  have hcmp : ∀ z : E p, ‖(Fy : E p → ℝ) z -
      ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫‖ ≤
      CT * dist h (g y) := by
    intro z
    have hd1 : dist (g y) h ≤ 1 := by
      rw [dist_comm]
      exact le_of_lt (hgy_t.trans_le hδtle1)
    have hcmd := countChannelReleaseUniform_projectedInner_testCompare W hW θ₀ hρ0 J hCJ
      (hJlip (g y) (hgH y hyS) h hh) (hJball (g y) (hgH y hyS)) (hJball h hh) hd1 z
    rw [dist_comm (g y) h] at hcmd
    rw [Real.norm_eq_abs, hFy_congr z, hCT]
    exact hcmd
  -- integrability of the raw limiting loss
  have hLh_int_lim : Integrable (fun z : E p =>
      ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫)
      (profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)) :=
    (Fh.integrable _).congr (Filter.Eventually.of_forall hFh_congr)
  have hLh_int_n : Integrable (fun z : E p =>
      ⟪weightedRadialClip W θ₀ ρ z - J h, W (weightedRadialClip W θ₀ ρ z - J h)⟫)
      (profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)) :=
    (Fh.integrable _).congr (Filter.Eventually.of_forall hFh_congr)
  -- the five integrals appearing in the squeeze, as named real numbers
  set Aterm : ℝ := ∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h,
      W (weightedRadialClip W θ₀ ρ z - J h)⟫
      ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)) with hAdef
  set Bterm : ℝ := ∫ z, (Fy : E p → ℝ) z
      ∂(profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)) with hBdef
  set B2term : ℝ := ∫ z, (Fy : E p → ℝ) z
      ∂(profileKernelOutputProbabilityMeasure K (Plim (g y)) : Measure (E p)) with hB2def
  set Cterm : ℝ := ∫ z, (Fy : E p → ℝ) z
      ∂(profileKernelOutputProbabilityMeasure K (Pbar n (g y)) : Measure (E p)) with hCdef
  set Dterm : ℝ := ∫ z, (Fy : E p → ℝ) z
      ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)) with hDdef
  set Eterm : ℝ := ∫ z, ⟪weightedRadialClip W θ₀ ρ z - J h,
      W (weightedRadialClip W θ₀ ρ z - J h)⟫
      ∂(profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)) with hEdef
  -- (vi) the two test-comparison estimates, at the limit and at `n`
  have hA : dist Aterm Bterm ≤ CT * dist h (g y) := by
    rw [hAdef, hBdef, Real.dist_eq]
    have h := countChannelReleaseUniform_abs_integral_sub_le_of_norm_le
      (μ := (profileKernelOutputProbabilityMeasure K (Plim h) : Measure (E p)))
      (Fy.integrable _) hLh_int_lim hcmp
    rw [abs_sub_comm] at h
    exact h
  have hE : dist Dterm Eterm ≤ CT * dist h (g y) := by
    rw [hDdef, hEdef, Real.dist_eq]
    exact countChannelReleaseUniform_abs_integral_sub_le_of_norm_le
      (μ := (profileKernelOutputProbabilityMeasure K (Pbar n h) : Measure (E p)))
      (Fy.integrable _) hLh_int_n hcmp
  -- (vii) law equicontinuity at the net centre, on the `n`-side and at the limit
  have hC : dist Cterm Dterm < e / 4 := by
    rw [hCdef, hDdef, Real.dist_eq]
    exact hneq Fy hFy_bd (g y) (hgH y hyS) h hh hgy_flip
  have hB : dist B2term Bterm ≤ e / 4 := by
    rw [hB2def, hBdef]
    have ht1 := (hTest Fy).tendsto_at (hgH y hyS)
    have ht2 := (hTest Fy).tendsto_at hh
    have htr : Tendsto (fun m => dist
        (∫ z, (Fy : E p → ℝ) z ∂(profileKernelOutputProbabilityMeasure K (Pbar m (g y)) :
          Measure (E p)))
        (∫ z, (Fy : E p → ℝ) z ∂(profileKernelOutputProbabilityMeasure K (Pbar m h) :
          Measure (E p))))
        atTop (𝓝 (dist
          (∫ z, (Fy : E p → ℝ) z ∂(profileKernelOutputProbabilityMeasure K (Plim (g y)) :
            Measure (E p)))
          (∫ z, (Fy : E p → ℝ) z ∂(profileKernelOutputProbabilityMeasure K (Plim h) :
            Measure (E p))))) := ht1.dist ht2
    refine le_of_tendsto htr ?_
    exact heq.mono fun m hm => by
      have h := hm Fy hFy_bd (g y) (hgH y hyS) h hh hgy_flip
      simpa only [Real.dist_eq] using h.le
  -- (viii) net-centre convergence
  have hD : dist B2term Cterm < e / 4 := by
    rw [hB2def, hCdef]
    simpa only [hFy] using hn1 y hyS
  -- (ix) assemble
  have hCTδ : CT * dist h (g y) ≤ e / 8 :=
    (mul_le_mul_of_nonneg_left hgy_t.le hCT0).trans hCTδt
  have hA' : dist Aterm Bterm ≤ e / 8 := hA.trans hCTδ
  have hE' : dist Dterm Eterm ≤ e / 8 := hE.trans hCTδ
  have hBB2 : dist Bterm B2term ≤ e / 4 := by
    rw [dist_comm]
    exact hB
  have hsum : dist Aterm Eterm < e := by
    have s1 : dist Aterm Eterm ≤ dist Aterm Dterm + dist Dterm Eterm :=
      dist_triangle Aterm Dterm Eterm
    have s2 : dist Aterm Dterm ≤ dist Aterm Cterm + dist Cterm Dterm :=
      dist_triangle Aterm Cterm Dterm
    have s3 : dist Aterm Cterm ≤ dist Aterm B2term + dist B2term Cterm :=
      dist_triangle Aterm B2term Cterm
    have s4 : dist Aterm B2term ≤ dist Aterm Bterm + dist Bterm B2term :=
      dist_triangle Aterm Bterm B2term
    linarith [s1, s2, s3, s4, hA', hBB2, hD, hC, hE']
  exact hsum

end NetSqueeze

/-! ## G. Supplying output convergence from the actual categorical states -/

/-- Uniform output convergence after a fixed Lipschitz change to the original
privacy input space. The coordinate Lipschitz constant affects only continuity,
not the privacy calibration. -/
theorem countChannelReleaseUniform_outputTest_of_input_map
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {L : ℝ≥0} (hT : LipschitzWith L T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {H : Set (E d)}
    (Pbar : ℕ → E d → ProbabilityMeasure (E d))
    (Plim : E d → ProbabilityMeasure (E d))
    (hinput : countStateUniformLipschitzTestConvergence (H := H) Pbar Plim) :
    CountChannelReleaseUniformOutputTest K H
      (fun n h => (Pbar n h).map hT.continuous.measurable.aemeasurable)
      (fun h => (Plim h).map hT.continuous.measurable.aemeasurable) := by
  intro F
  let G := K.boundedLipschitzLift hκ hκ1 F
  have hGC : LipschitzWith (⟨2 * ‖F‖ * Real.exp 1 * (L : ℝ), by positivity⟩ : ℝ≥0)
      (fun x => (G (T x) : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist ((G (T x) : ℂ)) (G (T y)) = dist (G (T x)) (G (T y)) :=
          Complex.isometry_ofReal.dist_eq _ _
      _ ≤ (2 * ‖F‖ * Real.exp 1) * dist (T x) (T y) :=
          (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F).dist_le_mul _ _
      _ ≤ (2 * ‖F‖ * Real.exp 1) * ((L : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hT.dist_le_mul x y) (by positivity)
      _ = _ := by
          change (2 * ‖F‖ * Real.exp 1) * ((L : ℝ) * dist x y) =
            (2 * ‖F‖ * Real.exp 1 * (L : ℝ)) * dist x y
          ring
  have hu := hinput (fun x => (G (T x) : ℂ)) ⟨_, hGC⟩
    ⟨‖G‖, fun x => by simpa only [Complex.norm_real] using G.norm_coe_le_norm (T x)⟩
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro e he
  filter_upwards [hu e he] with n hn h hh
  simpa only [integral_complex_ofReal, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    K.boundedLipschitzLift_integral_map_eq hκ hκ1 F T hT.continuous.measurable, G] using hn h hh

/-- Output equicontinuity retains the coordinate-map Lipschitz factor. -/
theorem countChannelReleaseUniform_output_integral_sub_le_map
    {d p n : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {L : ℝ≥0} (hT : LipschitzWith L T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q : CategoricalParameter d)
    {σ γ C : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (F : E p →ᵇ ℝ) (hF : ∀ z, |F z| ≤ C)
    (h h' : E d) (hh : q.val + σ • h ∈ openCategoricalSimplex d)
    (hh' : q.val + σ • h' ∈ openCategoricalSimplex d) :
    |(∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        ((countStateLaw (countStateLocalParameter q σ h) q γ n).map hT.continuous.measurable.aemeasurable) : Measure (E p))) -
      (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        ((countStateLaw (countStateLocalParameter q σ h') q γ n).map hT.continuous.measurable.aemeasurable) : Measure (E p)))| ≤
      4 * (d : ℝ) * (2 * C * Real.exp 1 * (L : ℝ)) * ((n : ℝ) * γ * σ) * dist h h' := by
  let G := K.boundedLipschitzLift hκ hκ1 F
  have hFnorm : ‖F‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr
    (fun z => by simpa only [Real.norm_eq_abs] using hF z)
  have hG : LipschitzWith (⟨2 * C * Real.exp 1, by positivity⟩ : ℝ≥0) G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist (G x) (G y) ≤ (2 * ‖F‖ * Real.exp 1) * dist x y :=
          (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F).dist_le_mul x y
      _ ≤ (2 * C * Real.exp 1) * dist x y := by gcongr
  have hGC : LipschitzWith (⟨2 * C * Real.exp 1 * (L : ℝ), by positivity⟩ : ℝ≥0)
      (fun x => (G (T x) : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist ((G (T x) : ℂ)) (G (T y)) = dist (G (T x)) (G (T y)) :=
          Complex.isometry_ofReal.dist_eq _ _
      _ ≤ (2 * C * Real.exp 1) * dist (T x) (T y) :=
          (hG).dist_le_mul _ _
      _ ≤ (2 * C * Real.exp 1) * ((L : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hT.dist_le_mul x y) (by positivity)
      _ = _ := by
          change (2 * C * Real.exp 1) * ((L : ℝ) * dist x y) =
            (2 * C * Real.exp 1 * (L : ℝ)) * dist x y
          ring
  have hi := countStateLaw_integral_sub_le (n := n)
    (K := (⟨2 * C * Real.exp 1 * (L : ℝ), by positivity⟩ : ℝ≥0)) q hσ hγ
    (fun x => (G (T x) : ℂ)) hGC
    (fun x => by simpa only [Complex.norm_real] using G.norm_coe_le_norm (T x)) h h' hh hh'
  simp only [integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, dist_eq_norm,
    K.boundedLipschitzLift_integral_map_eq hκ hκ1 F T hT.continuous.measurable, G] at hi ⊢
  convert hi using 1
  rfl

/-- Eventual output equicontinuity on a bounded local window after the
fixed map into the privacy input space. -/
theorem countChannelReleaseUniform_outputEquicontinuity_of_scales_map
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hHb : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (σ γ : ℕ → ℝ) (hσnonneg : ∀ n, 0 ≤ σ n) (hγnonneg : ∀ n, 0 ≤ γ n)
    (hσ : Tendsto σ atTop (𝓝 0))
    {L : ℝ} (hscale : Tendsto (fun n : ℕ => (n : ℝ) * γ n * σ n) atTop (𝓝 L)) :
    CountChannelReleaseUniformOutputEquicontinuity K H
      (fun n h => (countStateLaw (countStateLocalParameter q₀ (σ n) h) q₀ (γ n) n).map
        hT.continuous.measurable.aemeasurable) := by
  intro C hC e he
  let B : ℝ := |4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) * L| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim : Tendsto (fun n : ℕ => 4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) *
      ((n : ℝ) * γ n * σ n))
      atTop (𝓝 (4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) * L)) :=
    tendsto_const_nhds.mul hscale
  have hbound := hlim.eventually_lt_const (show
      4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) * L < B by
    dsimp [B]; linarith [le_abs_self (4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) * L)])
  have hmem := countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto q₀ hHb hσ
  refine ⟨e / B, div_pos he hB, ?_⟩
  filter_upwards [hbound, hmem] with n hn hnmem F hF h hh h' hh' hdist
  have hi := countChannelReleaseUniform_output_integral_sub_le_map (n := n) K T hT hκ hκ1 q₀
    (hσnonneg n) (hγnonneg n) hC F hF
    h h' (hnmem h hh) (hnmem h' hh')
  have hsmall : B * dist h h' < e := by
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp hdist
  have hbd : 4 * (d : ℝ) * (2 * C * Real.exp 1 * (LT : ℝ)) *
      ((n : ℝ) * γ n * σ n) * dist h h' < e :=
    (mul_le_mul_of_nonneg_right hn.le dist_nonneg).trans_lt hsmall
  exact hi.trans_lt hbd




/-- A fixed profile kernel sends uniform bounded-Lipschitz input convergence to
uniform convergence of every bounded continuous output test. Parameter and
output dimensions are independent. This is the output-test step of
`lem:finite-window-count-transfer`. -/
theorem countChannelReleaseUniform_outputTest_of_input
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {H : Set (E d)}
    (Pbar : ℕ → E d → ProbabilityMeasure (E d))
    (Plim : E d → ProbabilityMeasure (E d))
    (hinput : countStateUniformLipschitzTestConvergence (H := H) Pbar Plim) :
    CountChannelReleaseUniformOutputTest K H Pbar Plim := by
  intro F
  let G := K.boundedLipschitzLift hκ hκ1 F
  have hGC : LipschitzWith (⟨2 * ‖F‖ * Real.exp 1, by positivity⟩ : ℝ≥0)
      (fun x => (G x : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitz.comp
        (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F)
  have hu := hinput (fun x => (G x : ℂ)) ⟨_, hGC⟩
    ⟨‖G‖, fun x => by simpa only [Complex.norm_real] using G.norm_coe_le_norm x⟩
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro e he
  filter_upwards [hu e he] with n hn h hh
  simpa only [integral_complex_ofReal, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    profileKernelOutputProbabilityMeasure_coe,
    K.boundedLipschitzLift_integral_eq hκ hκ1, G] using hn h hh

/-- The two input integrals controlling a bounded output test have a
Lipschitz modulus depending only on the test's uniform bound. -/
theorem countChannelReleaseUniform_output_integral_sub_le
    {d p n : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q : CategoricalParameter d)
    {σ γ C : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (F : E p →ᵇ ℝ) (hF : ∀ z, |F z| ≤ C)
    (h h' : E d) (hh : q.val + σ • h ∈ openCategoricalSimplex d)
    (hh' : q.val + σ • h' ∈ openCategoricalSimplex d) :
    |(∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (countStateLaw (countStateLocalParameter q σ h) q γ n) : Measure (E p))) -
      (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (countStateLaw (countStateLocalParameter q σ h') q γ n) : Measure (E p)))| ≤
      4 * (d : ℝ) * (2 * C * Real.exp 1) * ((n : ℝ) * γ * σ) * dist h h' := by
  let G := K.boundedLipschitzLift hκ hκ1 F
  have hFnorm : ‖F‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr
    (fun z => by simpa only [Real.norm_eq_abs] using hF z)
  have hG : LipschitzWith (⟨2 * C * Real.exp 1, by positivity⟩ : ℝ≥0) G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist (G x) (G y) ≤ (2 * ‖F‖ * Real.exp 1) * dist x y :=
          (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F).dist_le_mul x y
      _ ≤ (2 * C * Real.exp 1) * dist x y := by gcongr
  have hGC : LipschitzWith (⟨2 * C * Real.exp 1, by positivity⟩ : ℝ≥0)
      (fun x => (G x : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitz.comp hG
  have hi := countStateLaw_integral_sub_le (n := n)
    (K := (⟨2 * C * Real.exp 1, by positivity⟩ : ℝ≥0)) q hσ hγ
    (fun x => (G x : ℂ)) hGC
    (fun x => by simpa only [Complex.norm_real] using G.norm_coe_le_norm x) h h' hh hh'
  simp only [integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, dist_eq_norm,
    profileKernelOutputProbabilityMeasure_coe,
    K.boundedLipschitzLift_integral_eq hκ hκ1, G] at hi ⊢
  convert hi using 1
  rfl

/-- The actual categorical local alternatives supply the output equicontinuity
certificate, including zero-dimensional states and the endpoints of κ. -/
theorem countChannelReleaseUniform_outputEquicontinuity_of_scales
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hHb : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (σ γ : ℕ → ℝ) (hσnonneg : ∀ n, 0 ≤ σ n) (hγnonneg : ∀ n, 0 ≤ γ n)
    (hσ : Tendsto σ atTop (𝓝 0))
    {L : ℝ} (hscale : Tendsto (fun n : ℕ => (n : ℝ) * γ n * σ n) atTop (𝓝 L)) :
    CountChannelReleaseUniformOutputEquicontinuity K H
      (fun n h => countStateLaw (countStateLocalParameter q₀ (σ n) h) q₀ (γ n) n) := by
  intro C hC e he
  let B : ℝ := |4 * (d : ℝ) * (2 * C * Real.exp 1) * L| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim : Tendsto (fun n : ℕ => 4 * (d : ℝ) * (2 * C * Real.exp 1) *
      ((n : ℝ) * γ n * σ n))
      atTop (𝓝 (4 * (d : ℝ) * (2 * C * Real.exp 1) * L)) :=
    tendsto_const_nhds.mul hscale
  have hbound := hlim.eventually_lt_const (show
      4 * (d : ℝ) * (2 * C * Real.exp 1) * L < B by
    dsimp [B]; linarith [le_abs_self (4 * (d : ℝ) * (2 * C * Real.exp 1) * L)])
  have hmem := countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto q₀ hHb hσ
  refine ⟨e / B, div_pos he hB, ?_⟩
  filter_upwards [hbound, hmem] with n hn hnmem F hF h hh h' hh' hdist
  have hi := countChannelReleaseUniform_output_integral_sub_le (n := n) K hκ hκ1 q₀
    (hσnonneg n) (hγnonneg n) hC F hF
    h h' (hnmem h hh) (hnmem h' hh')
  have hsmall : B * dist h h' < e := by
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp hdist
  have hbd : 4 * (d : ℝ) * (2 * C * Real.exp 1) *
      ((n : ℝ) * γ n * σ n) * dist h h' < e :=
    (mul_le_mul_of_nonneg_right hn.le dist_nonneg).trans_lt hsmall
  exact hi.trans_lt hbd


/-- The γ-scaled state specializes the arbitrary-scale output modulus. -/
theorem countChannelReleaseUniform_outputEquicontinuity_of_local_alternative
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hHb : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {L : ℝ} (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 L)) :
    CountChannelReleaseUniformOutputEquicontinuity K H
      (fun n h => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n) := by
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  exact countChannelReleaseUniform_outputEquicontinuity_of_scales K hκ hκ1 q₀ hHb
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) (fun n => dpGamma (ε n) (δ n))
    (fun _ => Real.sqrt_nonneg _) (fun n => dpGamma_nonneg (hε n) (hδ n)) hσ hscale

/-- Fixed bounded continuous output tests converge uniformly on the actual
categorical local window, with the Gaussian input law supplied by the count CLT. -/
theorem countChannelReleaseUniform_outputTest_of_local_alternative
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 L)) :
    CountChannelReleaseUniformOutputTest K H
      (fun n h => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n)
      (fun h => countStateLimitLaw A lambda_lim L h) :=
  countChannelReleaseUniform_outputTest_of_input K hκ hκ1 _ _
    (countStateLaw_uniformLipschitzTest_of_local_alternative q₀ A hA hHc
      ε δ hε hδ hτ hlam0 hlambda hscale)

/-- The actual categorical states supply both uniformity certificates for the
projected-loss family. No output-convergence hypothesis remains. -/
theorem countChannelReleaseUniform_projectedTest_of_local_alternative
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 L))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (J : E d →L[ℝ] E p)
    (hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ) :
    CountChannelReleaseUniformProjectedTestConvergence K H
      (fun n h => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n)
      (fun h => countStateLimitLaw A lambda_lim L h) W c ρ J := by
  apply countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous K hHc _ _
    (countChannelReleaseUniform_outputTest_of_local_alternative K hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlam0 hlambda hscale)
    (countChannelReleaseUniform_outputEquicontinuity_of_local_alternative K hκ hκ1 q₀
      (countState_isBounded_of_isCompact hHc) ε δ hε hδ hτ hscale)
    W hW c hρ J hJball (CJ := Real.sqrt ‖W‖ * ‖J‖) (by positivity)
  exact fun h _ h' _ => countChannelReleaseUniform_targetDeriv_lipschitz W J h h'

/-- Uniform projected risk for the actual categorical local experiment and a
possibly lower- or higher-dimensional differentiable target. The target
remainder, output-law convergence, equicontinuity and eventual containment in
the clipping ball are all derived. Finite zero-scale prefixes are allowed.
The remaining numerical scale limit is the same one used by the count CLT. -/
theorem countChannelReleaseUniform_projectedRisk_le_of_local_alternative
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 L))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K
          (countStateLaw
            (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
            (dpGamma (ε n) (δ n)) n)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K (countStateLimitLaw A lambda_lim L h)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) +
          ENNReal.ofReal e := by
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  have hw := countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    hΨ (fun n => Real.sqrt_nonneg _) hσpos hσ (countState_isBounded_of_isCompact hHc)
  obtain ⟨η, hη, hJ⟩ := hmargin
  have hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ := by
    intro h hh
    exact (hJ h hh).trans (sub_le_self _ hη.le)
  have hwn := eventually_weightedNorm_le_of_uniform_margin W hW c J
    (fun n h => (σ n)⁻¹ • (Ψ (q₀.val + σ n • h) - Ψ q₀.val)) H hJ
    ((countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero W hw hη).mono
      (fun n hn h hh => (hn h hh).le))
  exact countChannelReleaseUniform_projectedRisk_le K W hW c hρ _ _ _ J
    (countChannelReleaseUniform_projectedTest_of_local_alternative K hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlam0 hlambda hscale W hW c hρ J hJball)
    hw hJball hwn

/-- Paper-normalized categorical projected risk from the original budget
limits. Both λ ≥ 0 and τₙσₙ → √(1+λ) are derived, rather than supplied.
The covariance factor, fixed profile kernel and clipping margin keep their
explicit geometric meaning; no output convergence or risk bound is assumed. -/
theorem countChannelReleaseUniform_projectedRisk_le_of_budget
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K
          (countStateLaw
            (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
            (dpGamma (ε n) (δ n)) n)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K (countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) +
          ENNReal.ofReal e := by
  have hlam0 : 0 ≤ lambda_lim := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  exact countChannelReleaseUniform_projectedRisk_le_of_local_alternative K hκ hκ1 q₀ A hA
    hHc ε δ hε hδ hτ hlam0 hlambda
    (dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlambda)
    W hW c hρ Ψ J hΨ hmargin

/-! ## H. The exact finite-budget calibration -/

/-- Uniform bounded continuous output tests for the exact calibrated state.
All scale limits follow from the original budget assumptions. -/
theorem countChannelReleaseUniform_outputTest_of_calibrated_budget
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    CountChannelReleaseUniformOutputTest K H
      (fun n h => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpCalibratedEta κ (ε n) (δ n)) n)
      (fun h => countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h) := by
  obtain ⟨hη0, hηvar, hηmean⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hlam0 : 0 ≤ lambda_lim := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  exact countChannelReleaseUniform_outputTest_of_input K hκ hκ1 _ _
    (countStateLaw_uniformLipschitzTest_of_local_alternative_scales q₀ A hA hHc
      (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
      (fun n => dpCalibratedEta_nonneg hκ (hε n) (hδ n) hκ1)
      hσ hη0 hlam0 hηvar hηmean)

/-- The projected-loss family converges uniformly for the calibrated release. -/
theorem countChannelReleaseUniform_projectedTest_of_calibrated_budget
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (J : E d →L[ℝ] E p)
    (hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ) :
    CountChannelReleaseUniformProjectedTestConvergence K H
      (fun n h => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpCalibratedEta κ (ε n) (δ n)) n)
      (fun h => countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h) W c ρ J := by
  obtain ⟨_, _, hηmean⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  apply countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous K hHc _ _
    (countChannelReleaseUniform_outputTest_of_calibrated_budget K hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlambda hshare)
    (countChannelReleaseUniform_outputEquicontinuity_of_scales K hκ hκ1 q₀
      (countState_isBounded_of_isCompact hHc)
      (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
      (fun n => dpCalibratedEta_nonneg hκ (hε n) (hδ n) hκ1) hσ hηmean)
    W hW c hρ J hJball (CJ := Real.sqrt ‖W‖ * ‖J‖) (by positivity)
  exact fun h _ h' _ => countChannelReleaseUniform_targetDeriv_lipschitz W J h h'

/-- Uniform risk for the actual η-calibrated categorical state and a differentiable
vector target, including λ = 0, κ endpoints and finite zero-budget prefixes.
The same index works for every h in H. The input profile still uses Euclidean
free coordinates; its transport to the manuscript's half-L¹ space is separate. -/
theorem countChannelReleaseUniform_projectedRisk_le_of_calibrated_budget
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ (E d) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K
          (countStateLaw
            (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
            (dpCalibratedEta κ (ε n) (δ n)) n)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K (countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) +
          ENNReal.ofReal e := by
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  have hw := countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    hΨ (fun n => Real.sqrt_nonneg _) hσpos hσ (countState_isBounded_of_isCompact hHc)
  obtain ⟨η, hη, hJ⟩ := hmargin
  have hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ := by
    intro h hh
    exact (hJ h hh).trans (sub_le_self _ hη.le)
  have hwn := eventually_weightedNorm_le_of_uniform_margin W hW c J
    (fun n h => (σ n)⁻¹ • (Ψ (q₀.val + σ n • h) - Ψ q₀.val)) H hJ
    ((countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero W hw hη).mono
      (fun n hn h hh => (hn h hh).le))
  exact countChannelReleaseUniform_projectedRisk_le K W hW c hρ _ _ _ J
    (countChannelReleaseUniform_projectedTest_of_calibrated_budget K hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlambda hshare W hW c hρ J hJball)
    hw hJball hwn

/-! ## I. Transport to the original privacy input space -/

/-- Calibrated output convergence after a fixed Lipschitz input map. -/
theorem countChannelReleaseUniform_outputTest_of_calibrated_budget_map
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    CountChannelReleaseUniformOutputTest K H
      (fun n h => (countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpCalibratedEta κ (ε n) (δ n)) n).map hT.continuous.measurable.aemeasurable)
      (fun h => (countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h).map
        hT.continuous.measurable.aemeasurable) := by
  obtain ⟨hη0, hηvar, hηmean⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hlam0 : 0 ≤ lambda_lim := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  exact countChannelReleaseUniform_outputTest_of_input_map K T hT hκ hκ1 _ _
    (countStateLaw_uniformLipschitzTest_of_local_alternative_scales q₀ A hA hHc
      (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
      (fun n => dpCalibratedEta_nonneg hκ (hε n) (hδ n) hκ1)
      hσ hη0 hlam0 hηvar hηmean)

/-- The projected-loss family converges uniformly for the calibrated release. -/
theorem countChannelReleaseUniform_projectedTest_of_calibrated_budget_map
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (J : E d →L[ℝ] E p)
    (hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ) :
    CountChannelReleaseUniformProjectedTestConvergence K H
      (fun n h => (countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpCalibratedEta κ (ε n) (δ n)) n).map hT.continuous.measurable.aemeasurable)
      (fun h => (countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h).map
        hT.continuous.measurable.aemeasurable) W c ρ J := by
  obtain ⟨_, _, hηmean⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  apply countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous K hHc _ _
    (countChannelReleaseUniform_outputTest_of_calibrated_budget_map K T hT hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlambda hshare)
    (countChannelReleaseUniform_outputEquicontinuity_of_scales_map K T hT hκ hκ1 q₀
      (countState_isBounded_of_isCompact hHc)
      (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      (fun n => dpCalibratedEta κ (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
      (fun n => dpCalibratedEta_nonneg hκ (hε n) (hδ n) hκ1) hσ hηmean)
    W hW c hρ J hJball (CJ := Real.sqrt ‖W‖ * ‖J‖) (by positivity)
  exact fun h _ h' _ => countChannelReleaseUniform_targetDeriv_lipschitz W J h h'

/-- Uniform risk for the actual η-calibrated categorical state and a differentiable
vector target, including λ = 0, κ endpoints and finite zero-budget prefixes.
The same index works for every h in H. The input profile uses the original
space X; T supplies its coordinates and need not preserve Euclidean distances. -/
theorem countChannelReleaseUniform_projectedRisk_le_of_calibrated_budget_map
    {d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K
          ((countStateLaw
            (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
            (dpCalibratedEta κ (ε n) (δ n)) n).map hT.continuous.measurable.aemeasurable)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K ((countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h).map
          hT.continuous.measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) +
          ENNReal.ofReal e := by
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  have hw := countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    hΨ (fun n => Real.sqrt_nonneg _) hσpos hσ (countState_isBounded_of_isCompact hHc)
  obtain ⟨η, hη, hJ⟩ := hmargin
  have hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ := by
    intro h hh
    exact (hJ h hh).trans (sub_le_self _ hη.le)
  have hwn := eventually_weightedNorm_le_of_uniform_margin W hW c J
    (fun n h => (σ n)⁻¹ • (Ψ (q₀.val + σ n • h) - Ψ q₀.val)) H hJ
    ((countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero W hw hη).mono
      (fun n hn h hh => (hn h hh).le))
  exact countChannelReleaseUniform_projectedRisk_le K W hW c hρ _ _ _ J
    (countChannelReleaseUniform_projectedTest_of_calibrated_budget_map K T hT hκ hκ1 q₀ A hA hHc
      ε δ hε hδ hτ hlambda hshare W hW c hρ J hJball)
    hw hJball hwn

/-! ## J. One actual half-L¹ release for both privacy and risk -/

/-- The actual count release on the manuscript's zero-sum half-L¹ space.
The baseline coordinate is restored before applying the profile kernel. -/
def countStateCenteredRelease {d p n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (η : ℝ) : Mechanism (Option (Fin d)) (E p) n :=
  countChannelRelease K
    (fun S => countStateCenteredEmbedding (countStateVector q₀ η n S))
    (measurable_of_countable _)

/-- Record-level privacy uses the exact half-L¹ sensitivity η, not the
Euclidean Lipschitz constant used in the convergence proof. -/
theorem countStateCenteredRelease_isApproxDP {d p n : ℕ} {κ ε δ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (countStateCenteredRelease (n := n) K q₀ (dpCalibratedEta κ ε δ)) ε δ := by
  apply isApproxDP_countChannelRelease K _ _ hκ hκ1 hε hδ
  intro S T hST
  rw [countStateCenteredEmbedding_adjacent_dist q₀ _ hST,
    abs_of_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)]

/-- The risk identity uses the law of the same query as the privacy theorem.
It holds for every measurable loss and every finite-sample query scale. -/
theorem countStateCenteredRelease_mechanismRisk {d p n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q q₀ : CategoricalParameter d) (η : ℝ) (loss : E p → ℝ≥0∞)
    (hloss : Measurable loss) :
    mechanismRisk (countStateCenteredRelease (n := n) K q₀ η)
        (iidLaw (categoricalLaw q) n) loss =
      profileRisk K ((countStateLaw q q₀ η n).map
        countStateCenteredEmbedding_measurable.aemeasurable) loss := by
  rw [countStateCenteredRelease, countChannelRelease,
    K.mechanismRisk_eq_profileRisk_map _ _ _ loss hloss]
  congr 1
  change (iidLaw (categoricalLaw q) n).map
      (fun S => countStateCenteredEmbedding (countStateVector q₀ η n S)) =
    ((iidLaw (categoricalLaw q) n).map (countStateVector q₀ η n)).map
      countStateCenteredEmbedding
  rw [Measure.map_map countStateCenteredEmbedding_measurable (measurable_of_countable _)]
  rfl

/-- Uniform projected risk for the same actual half-L¹ mechanism certified
private above. Neither its output law nor a risk limit is supplied by the caller.
This is the canonical categorical upper half of `lem:finite-window-count-transfer`;
`CountChannelModelRisk` supplies the general cell map and minimax upper bound. -/
theorem countStateCenteredRelease_uniform_projectedRisk {d p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      mechanismRisk (countStateCenteredRelease K q₀ (dpCalibratedEta κ (ε n) (δ n)))
          (iidLaw (categoricalLaw (countStateLocalParameter q₀
            (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)) n)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K ((countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h).map
          countStateCenteredEmbedding_measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  have hr := countChannelReleaseUniform_projectedRisk_le_of_calibrated_budget_map K
    countStateCenteredEmbedding countStateCenteredEmbedding_lipschitz
    hκ hκ1 q₀ A hA hHc ε δ hε hδ hτ hlambda hshare W hW c hρ Ψ J hΨ hmargin
  intro e he
  filter_upwards [hr e he] with n hn h hh
  have hm := countStateCenteredRelease_mechanismRisk (n := n) K
    (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
    (dpCalibratedEta κ (ε n) (δ n))
    (fun z => quadraticLoss W
      ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
        (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ q₀.val))
      (weightedRadialClip W c ρ z))
    ((measurable_quadraticLoss W _).comp (weightedRadialClip_measurable W c ρ))
  exact hm.trans_le (hn h hh)

/-- The manuscript's original-scale estimator, using the same half-L¹ release
followed by the loss-weighted clip and affine reconstruction. -/
def countStateCenteredEstimator {d p n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (η : ℝ) (W : E p →L[ℝ] E p)
    (c : E p) (ρ : ℝ) (ψ₀ : E p) (σ : ℝ) : EstimatorKernel (Option (Fin d)) n p :=
  (countStateCenteredRelease K q₀ η).postprocess
    (countChannelEstimatorPostprocess (weightedRadialClip W c ρ) ψ₀ σ)
    (measurable_countChannelEstimatorPostprocess _ (weightedRadialClip_measurable W c ρ) ψ₀ σ)

/-- Exact privacy of the original-scale estimator, including zero budgets
and arbitrary affine readout scales at finite indices. -/
theorem countStateCenteredEstimator_isApproxDP {d p n : ℕ} {κ ε δ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (W : E p →L[ℝ] E p)
    (c : E p) (ρ : ℝ) (ψ₀ : E p) (σ : ℝ) :
    IsApproxDP (countStateCenteredEstimator (n := n) K q₀ (dpCalibratedEta κ ε δ)
      W c ρ ψ₀ σ) ε δ :=
  IsApproxDP.postprocess _ (countStateCenteredRelease_isApproxDP K q₀ hκ hκ1 hε hδ) _ _

/-- Original-scale risk of the actual private estimator, normalized by σₙ⁻².
This connects the finite-budget privacy certificate and the uniform Gaussian
mixture bound without an external mechanism or output-law hypothesis. -/
theorem countStateCenteredEstimator_uniform_normalizedRisk {d p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E d → E p) (J : E d →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J q₀.val)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        quadraticRisk (countStateCenteredEstimator K q₀ (dpCalibratedEta κ (ε n) (δ n))
          W c ρ (Ψ q₀.val) (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
          (iidLaw (categoricalLaw (countStateLocalParameter q₀
            (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)) n)
          W (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) ≤
        profileRisk K ((countStateLimitLaw A lambda_lim (Real.sqrt (1 + lambda_lim)) h).map
          countStateCenteredEmbedding_measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  have hr := countStateCenteredRelease_uniform_projectedRisk K hκ hκ1 q₀ A hA hHc
    ε δ hε hδ hτ hlambda hshare W hW c hρ Ψ J hΨ hmargin
  intro e he
  filter_upwards [hr e he, eventually_gt_atTop (0 : ℕ),
    dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hnpos hγ h hh
  have hσsq := dpSigmaSq_pos_of_pos hnpos (hε n) (hδ n) hγ
  have hσ : Real.sqrt (dpSigmaSq n (ε n) (δ n)) ≠ 0 := (Real.sqrt_pos.mpr hσsq).ne'
  have hi := countChannelEstimatorPostprocess_normalizedRisk
    (countStateCenteredRelease (n := n) K q₀ (dpCalibratedEta κ (ε n) (δ n)))
    (iidLaw (categoricalLaw (countStateLocalParameter q₀
      (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)) n)
    (weightedRadialClip W c ρ) (weightedRadialClip_measurable W c ρ)
    (Ψ q₀.val) (Ψ (q₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))
    (Real.sqrt (dpSigmaSq n (ε n) (δ n))) hσ W
  simpa only [inv_pow, Real.sq_sqrt hσsq.le, countStateCenteredEstimator] using
    hi.trans_le (hn h hh)

end FormalDP
