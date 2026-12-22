import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk

/-!
# PrivateStatistics / DPCountChannelComposition

The lower bound in `lem:finite-window-count-transfer` uses
**random-index composition**. In the count experiment,
the stage-`n` output law of
the count channel is the mixture

> `out n h = (state n h).bind (Q n ·)`

of the stage-`n` *state* law (the law of `γ_n (C_n − n π₀)`, whose limit is the
Gaussian state of `eq:multinomial-state-limit`) with the stage-`n` *readout*
kernel `Q n` (the count channel readout, whose locally uniform limit is
`eq:count-kernel-local-convergence`).  Its limit is the Gaussian output mixture
`eq:gaussian-kernel-output-mixture`, i.e. the abstract
`dpExpandingWindowOutputLaw K (input h)`
(`PrivateStatistics/DPExpandingWindowCountRisk.lean`).

This composition supplies the output convergence hypothesis `hout` of
the finite-window transfer argument. The proof combines tightness of the
states with `eq:count-kernel-local-convergence` on compact sets and
the distributional limit in `eq:multinomial-state-limit` for the
state variable.

## The three inputs, and the split

Testing the difference against a fixed bounded continuous test and splitting at
a compact set `C₀` (the compact set on which the states are tight) gives

```
|∫ φ d(out n) − ∫ φ d(K ∘ₘ input)| ≤ sup_{x ∈ C₀} |∫φ dQ_n x − ∫φ dK x|
    + 2‖φ‖ · state_n(C₀ᶜ) + |∫ (∫φ dK x) d(state n) − ∫ (∫φ dK x) d(input)| .
```

* the first term uses local uniform convergence for the test function `φ`:
  `Papers/PreciseEfficiency/Setup/DPCountChannelLattice.lean`
  `eventually_forall_le_of_countReadoutChannel` (restricted to the lattice
  points inside `C₀`, which is all the state sees);
* the second is the tightness of the states, whose quantitative form is the
  subgaussian count-tail family of `Probability/Counts.lean`
  (`iidCountLaw_subgaussian`, `iidCountLaw_abs_tail`, `iidCountLaw_max_tail`);
* the third term uses convergence of the state laws, via
  `Papers/PreciseEfficiency/Setup/DPCountStateLimit.lean`
  `countStateLaw_uniformLipschitzTest_of_local_alternative`, applied to the test
  `x ↦ ∫ φ dK_x`; the `ProfileKernel` modulus makes that test uniformly
  Lipschitz, which is how the state limit (stated for uniformly-Lipschitz
  tests) is applied here.

## What this file contains

* `dpCountChannelComposition_bind_lintegral` — the `bind` identity for the
  stage-`n` output law (the lintegral form, since a Bochner `integral_bind` is
  not in this Mathlib);
* `dpCountChannelComposition_outputLaw_lintegral` — the `bind` identity for
  `dpExpandingWindowOutputLaw`;
* `dpCountChannelComposition_fibre_le_ofReal_norm` — every fibre of a profile
  kernel has expectation at most `ofReal ‖φ‖`, the bound that makes the
  off-`C₀` term small;
* `dpCountChannelComposition_tail_le` — the off-`C₀` lintegral estimate;
* `dpCountChannelCompositionTarget` gives the precise statement
  of the composition, with all three inputs as hypotheses and the two
  proof steps described below.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FormalDP

variable {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]

/-- **The `bind` identity of the stage-`n` output law.**  The output law
`Q ∘ₘ state` of the readout kernel fed with the state law integrates a test as
the iterated lintegral.  This is `Measure.lintegral_bind`
(`MeasureTheory/Measure/GiryMonad.lean`); the composition is stated with
`ℝ≥0∞`-valued tests because this Mathlib has no Bochner `integral_bind`. -/
theorem dpCountChannelComposition_bind_lintegral
    (state : Measure E) [IsProbabilityMeasure state] (Q : E → Measure W)
    (hQ : AEMeasurable Q state) (g : W → ℝ≥0∞) (hg : AEMeasurable g (Q ∘ₘ state)) :
    ∫⁻ w, g w ∂(Q ∘ₘ state) = ∫⁻ x, ∫⁻ w, g w ∂(Q x) ∂state :=
  Measure.lintegral_bind hQ hg

/-- The same identity for the limit mixture `dpExpandingWindowOutputLaw K P`,
which is `K.kernel ∘ₘ P`. -/
theorem dpCountChannelComposition_outputLaw_lintegral {κ : ℝ} {E W : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace W]
    (K : ProfileKernel κ E W) (P : ProbabilityMeasure E) (g : W → ℝ≥0∞)
    (hg : AEMeasurable g ((P : Measure E).bind K.kernel)) :
    ∫⁻ w, g w ∂(dpExpandingWindowOutputLaw K P : Measure W)
      = ∫⁻ x, ∫⁻ w, g w ∂(K.kernel x) ∂(P : Measure E) := by
  rw [dpExpandingWindowOutputLaw_coe]
  exact Measure.lintegral_bind (Kernel.aemeasurable K.kernel) hg

/-- **Every fibre of the limit kernel has expectation at most `ofReal ‖φ‖`.**
This is the bound that makes the off-`C₀` term of the split negligible; it is
`BoundedContinuousFunction.norm_integral_le_norm` transported to `ℝ≥0∞` through
`MeasureTheory.ofReal_integral_eq_lintegral_ofReal`. -/
theorem dpCountChannelComposition_fibre_le_ofReal_norm {κ : ℝ} {E W : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] (K : ProfileKernel κ E W) (x : E) (φ : W →ᵇ ℝ)
    (hφ : ∀ w, 0 ≤ φ w) :
    ∫⁻ w, ENNReal.ofReal (φ w) ∂(K.kernel x) ≤ ENNReal.ofReal ‖φ‖ := by
  haveI : IsProbabilityMeasure (K.kernel x) := inferInstance
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (φ.integrable (K.kernel x))
    (Eventually.of_forall hφ)]
  have h := BoundedContinuousFunction.norm_integral_le_norm (K.kernel x) φ
  rw [Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg_of_ae (Eventually.of_forall hφ))] at h
  exact ENNReal.ofReal_le_ofReal h

/-- **The off-`C₀` estimate of the split.**  A test bounded by `c` integrates
on `C₀ᶜ` to at most `c · μ(C₀ᶜ)`. -/
theorem dpCountChannelComposition_tail_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (A : E → ℝ≥0∞) (c : ℝ≥0∞) (hA : ∀ x, A x ≤ c)
    {C₀ : Set E} :
    ∫⁻ x in C₀ᶜ, A x ∂μ ≤ c * μ C₀ᶜ := by
  calc ∫⁻ x in C₀ᶜ, A x ∂μ ≤ ∫⁻ _x in C₀ᶜ, c ∂μ :=
        lintegral_mono hA
    _ = c * μ C₀ᶜ := by
        rw [lintegral_const, Measure.restrict_apply_univ]

/-- The split of a lintegral at a compact set: the two pieces are the
`C₀`-part (where the kernel converges locally uniformly) and its complement
(which the states charge by at most their tightness error). -/
theorem dpCountChannelComposition_lintegral_split {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (A : E → ℝ≥0∞) {C₀ : Set E} (hC₀ : MeasurableSet C₀) :
    ∫⁻ x, A x ∂μ = ∫⁻ x in C₀, A x ∂μ + ∫⁻ x in C₀ᶜ, A x ∂μ :=
  (lintegral_add_compl A hC₀).symm

/-- A fibre expectation is bounded by `c` times the total mass of the fibre
measure.  No probability assumption is used. -/
theorem dpCountChannelComposition_fibre_le (g : W → ℝ≥0∞) (c : ℝ≥0∞)
    (hgc : ∀ w, g w ≤ c) (x : E) {ν : Kernel E W} :
    ∫⁻ w, g w ∂(ν x) ≤ c * (ν x) univ :=
  (lintegral_mono hgc).trans_eq (lintegral_const c)

variable {κ : ℝ} {E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace W]

/-- **The upper one-sided bound of the composition.**  Testing the stage-`n`
output law against `g`, splitting at `C₀` and using the local uniformity of the
kernel on `C₀` (which is `hlocal`, the `μ`-a.e. form of segment 2b) gives

`∫⁻ g d(Q_n ∘ₘ state_n) ≤ ∫⁻ x, (∫⁻ g dK_x) d(state_n) + ε + c · state_n(C₀ᶜ)`.

This is one of the two sides of the sandwich whose `limsup`/`liminf` passage is
`dpCountChannelCompositionTarget`. -/
theorem dpCountChannelComposition_upper_le (K : ProfileKernel κ E W) (Q : Kernel E W)
    [IsMarkovKernel Q] (state : Measure E) [IsProbabilityMeasure state] (g : W → ℝ≥0∞)
    (hg : Measurable g) (c : ℝ≥0∞) (hgc : ∀ w, g w ≤ c) {C₀ : Set E}
    (hC₀ : MeasurableSet C₀) {ε : ℝ≥0∞}
    (hlocal : ∀ᵐ x ∂state, x ∈ C₀ →
      (∫⁻ w, g w ∂(Q x)) ≤ (∫⁻ w, g w ∂(K.kernel x)) + ε) :
    ∫⁻ w, g w ∂(Q ∘ₘ state) ≤
      ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε + c * state C₀ᶜ := by
  have hQm : Measurable fun x : E => ∫⁻ w, g w ∂(Q x) := hg.lintegral_kernel
  have hKm : Measurable fun x : E => ∫⁻ w, g w ∂(K.kernel x) := hg.lintegral_kernel
  have hQc : ∀ x : E, (∫⁻ w, g w ∂(Q x)) ≤ c := fun x => by
    calc (∫⁻ w, g w ∂(Q x)) ≤ c * (Q x) univ :=
          dpCountChannelComposition_fibre_le g c hgc x
      _ = c * 1 := by rw [measure_univ]
      _ = c := mul_one c
  have hεC₀ : ε * state C₀ ≤ ε := by
    have hC₀one : state C₀ ≤ 1 := (measure_mono (subset_univ C₀)).trans_eq measure_univ
    calc ε * state C₀ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have hloc : ∀ᵐ x ∂(state.restrict C₀),
      (∫⁻ w, g w ∂(Q x)) ≤ (∫⁻ w, g w ∂(K.kernel x)) + ε := by
    rw [ae_restrict_iff' hC₀]
    exact hlocal
  have h₁ : ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state ≤
      ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε * state C₀ := by
    calc ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state
        ≤ ∫⁻ x in C₀, ((∫⁻ w, g w ∂(K.kernel x)) + ε) ∂state := lintegral_mono_ae hloc
      _ = ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε * state C₀ := by
          rw [lintegral_add_left hKm, lintegral_const, Measure.restrict_apply_univ]
  have h₂ : ∫⁻ x in C₀ᶜ, (∫⁻ w, g w ∂(Q x)) ∂state ≤ c * state C₀ᶜ :=
    dpCountChannelComposition_tail_le state (fun x : E => ∫⁻ w, g w ∂(Q x)) c hQc
  rw [dpCountChannelComposition_bind_lintegral state Q (Kernel.aemeasurable Q) g hg.aemeasurable,
    ← lintegral_add_compl (fun x : E => ∫⁻ w, g w ∂(Q x)) hC₀]
  calc ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state
        + ∫⁻ x in C₀ᶜ, (∫⁻ w, g w ∂(Q x)) ∂state
      ≤ (∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε * state C₀) + c * state C₀ᶜ :=
        add_le_add h₁ h₂
    _ ≤ (∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε) + c * state C₀ᶜ := by
        have hC₀' : ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state ≤
            ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂state := by
          simpa only [Measure.restrict_univ] using lintegral_mono_set (subset_univ C₀)
        exact add_le_add (add_le_add hC₀' hεC₀) le_rfl
    _ = ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂state + ε + c * state C₀ᶜ := by rw [add_assoc]

/-- **The lower one-sided bound of the composition**, the mirror of
`dpCountChannelComposition_upper_le`:

`∫⁻ x, (∫⁻ g dK_x) d(state_n) ≤ ∫⁻ g d(Q_n ∘ₘ state_n) + ε + c · state_n(C₀ᶜ)`.

Together the two bounds are the sandwich whose `liminf`/`limsup` passage is
`dpCountChannelCompositionTarget`. -/
theorem dpCountChannelComposition_lower_le (K : ProfileKernel κ E W) (Q : Kernel E W)
    [IsMarkovKernel Q] (state : Measure E) [IsProbabilityMeasure state] (g : W → ℝ≥0∞)
    (hg : Measurable g) (c : ℝ≥0∞) (hgc : ∀ w, g w ≤ c) {C₀ : Set E}
    (hC₀ : MeasurableSet C₀) {ε : ℝ≥0∞}
    (hlocal : ∀ᵐ x ∂state, x ∈ C₀ →
      (∫⁻ w, g w ∂(K.kernel x)) ≤ (∫⁻ w, g w ∂(Q x)) + ε) :
    ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂state ≤
      ∫⁻ w, g w ∂(Q ∘ₘ state) + ε + c * state C₀ᶜ := by
  have hQm : Measurable fun x : E => ∫⁻ w, g w ∂(Q x) := hg.lintegral_kernel
  have hKm : Measurable fun x : E => ∫⁻ w, g w ∂(K.kernel x) := hg.lintegral_kernel
  have hKc : ∀ x : E, (∫⁻ w, g w ∂(K.kernel x)) ≤ c := fun x => by
    haveI : IsProbabilityMeasure (K.kernel x) := inferInstance
    calc (∫⁻ w, g w ∂(K.kernel x)) ≤ c * (K.kernel x) univ :=
          dpCountChannelComposition_fibre_le g c hgc x
      _ = c * 1 := by rw [measure_univ]
      _ = c := mul_one c
  have hQc : ∀ x : E, (∫⁻ w, g w ∂(Q x)) ≤ c := fun x => by
    calc (∫⁻ w, g w ∂(Q x)) ≤ c * (Q x) univ :=
          dpCountChannelComposition_fibre_le g c hgc x
      _ = c * 1 := by rw [measure_univ]
      _ = c := mul_one c
  have hεC₀ : ε * state C₀ ≤ ε := by
    have hC₀one : state C₀ ≤ 1 := (measure_mono (subset_univ C₀)).trans_eq measure_univ
    calc ε * state C₀ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have hloc : ∀ᵐ x ∂(state.restrict C₀),
      (∫⁻ w, g w ∂(K.kernel x)) ≤ (∫⁻ w, g w ∂(Q x)) + ε := by
    rw [ae_restrict_iff' hC₀]
    exact hlocal
  have h₁ : ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state ≤
      ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state + ε * state C₀ := by
    calc ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state
        ≤ ∫⁻ x in C₀, ((∫⁻ w, g w ∂(Q x)) + ε) ∂state := lintegral_mono_ae hloc
      _ = ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state + ε * state C₀ := by
          rw [lintegral_add_left hQm, lintegral_const, Measure.restrict_apply_univ]
  have h₂ : ∫⁻ x in C₀ᶜ, (∫⁻ w, g w ∂(K.kernel x)) ∂state ≤ c * state C₀ᶜ :=
    dpCountChannelComposition_tail_le state (fun x : E => ∫⁻ w, g w ∂(K.kernel x)) c hKc
  rw [← lintegral_add_compl (fun x : E => ∫⁻ w, g w ∂(K.kernel x)) hC₀,
    dpCountChannelComposition_bind_lintegral state Q (Kernel.aemeasurable Q) g hg.aemeasurable]
  calc ∫⁻ x in C₀, (∫⁻ w, g w ∂(K.kernel x)) ∂state
        + ∫⁻ x in C₀ᶜ, (∫⁻ w, g w ∂(K.kernel x)) ∂state
      ≤ (∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state + ε * state C₀) + c * state C₀ᶜ :=
        add_le_add h₁ h₂
    _ ≤ (∫⁻ x, (∫⁻ w, g w ∂(Q x)) ∂state + ε) + c * state C₀ᶜ := by
        have hC₀' : ∫⁻ x in C₀, (∫⁻ w, g w ∂(Q x)) ∂state ≤
            ∫⁻ x, (∫⁻ w, g w ∂(Q x)) ∂state := by
          simpa only [Measure.restrict_univ] using lintegral_mono_set (subset_univ C₀)
        exact add_le_add (add_le_add hC₀' hεC₀) le_rfl
    _ = ∫⁻ x, (∫⁻ w, g w ∂(Q x)) ∂state + ε + c * state C₀ᶜ := by rw [add_assoc]

section Target

variable {κ : ℝ} {E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]

/-- **The composition target.**

`dpCountChannelCompositionTarget K state Q P₀` is the statement that the
stage-`n` output laws `state_n.bind (Q n)` converge weakly to the Gaussian
mixture `dpExpandingWindowOutputLaw K P₀`.  Its hypotheses are exactly the three
inputs of the split above:

* `hstate` — segment 3 at the test `x ↦ ∫ φ dK_x`: the state laws converge
  against that test to `P₀`.  This is
  `countStateLaw_uniformLipschitzTest_of_local_alternative`
  (`Setup/DPCountStateLimit.lean`) together with the uniform Lipschitz
  continuity of `x ↦ ∫ φ dK_x`, which follows from `ProfileKernel`'s modulus;
* `hlocal` — segment 2b (`eventually_forall_le_of_countReadoutChannel`,
  `Setup/DPCountChannelLattice.lean`): for every test, the fibre
  expectations converge uniformly on `C₀` (on the lattice points of `C₀`, which
  is all the state charges);
* `htight` — the states are tight: `state_n(C₀ᶜ) → 0`, quantitatively the
  subgaussian count tails (`Probability/Counts.lean`).

The remaining step is the *sandwich*: for each test `φ` and each `ε > 0`,
`dpCountChannelComposition_lintegral_split` and the bricks above bound
`∫⁻ φ d(out n)` from above by
`∫⁻ x, (∫⁻ φ dK x) ∂(state n) + ofReal ε + ofReal ‖φ‖ · (state n)(C₀ᶜ)`, and
from below symmetrically; `Filter.Tendsto.limsup_eq`,
`liminf_le_liminf`/`limsup_le_limsup`, and
`ENNReal.le_of_forall_pos_le_add` then give the equality of liminf and limsup,
and `tendsto_of_le_liminf_of_limsup_le` yields the `Tendsto`.  This last step is
*not* formalized here. -/
def dpCountChannelCompositionTarget (K : ProfileKernel κ E W)
    (state : ℕ → ProbabilityMeasure E) (Q : ℕ → Kernel E W) [∀ n, IsMarkovKernel (Q n)]
    (P₀ : ProbabilityMeasure E) : Prop :=
  Tendsto (fun n => ⟨(state n : Measure E).bind (Q n), inferInstance⟩) atTop
    (𝓝 (dpExpandingWindowOutputLaw K P₀))

end Target

/-! ## 5. The closure of `dpCountChannelCompositionTarget`

The two one-sided estimates of §2 are the *sandwich*

```
∫⁻ x, (∫⁻ φ dK_x) ∂(state n) − (ε + c · (state n)(C₀ᶜ))
    ≤ ∫⁻ φ d(out n)
    ≤ ∫⁻ x, (∫⁻ φ dK_x) ∂(state n) + (ε + c · (state n)(C₀ᶜ))
```

with the limit `A := ∫⁻ w, φ w ∂(dpExpandingWindowOutputLaw K P₀)`.  The
`limsup`/`liminf` passage and the `ε → 0` step below turn it into
`Tendsto (fun n ↦ ∫⁻ φ d(out n)) atTop (𝓝 A)`, and the `ℝ≥0∞`-test criterion
`ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto` then gives the weak
convergence of the output laws `dpCountChannelCompositionTarget`.

The three *named bridges* below are the interface of this file; each is exactly
the composite of one paper input with the (bookkeeping) transport that the
paper input needs, and none of them is a weakening of
`dpCountChannelCompositionTarget` — the target itself is untouched.

* `hstate` — segment 3 at the test `x ↦ ∫ φ dK_x`.  Supplier :
  `countStateLaw_uniformLipschitzTest_of_local_alternative`
  (`FormalDP/Papers/PreciseEfficiency/Setup/DPCountStateLimit.lean`), which is
  *uniform* in the window `H`; specialising it to one `h` gives, for the
  uniformly-Lipschitz real test `x ↦ ∫ φ dK_x`, the convergence of
  `∫ x, (∫ φ dK_x) ∂(state n)`.  The transports are: the profile modulus makes
  `x ↦ ∫ φ dK_x` uniformly Lipschitz (`ProfileKernel.boundedLipschitzLift_lipschitzWith`
  and `ProfileKernel.boundedLipschitzLift_apply`,
  `FormalDP/PrivateStatistics/Risk/CountProfile.lean`), and the Bochner
  integral is identified with the `ℝ≥0∞`-lintegral of the test through
  `MeasureTheory.ofReal_integral_eq_lintegral_ofReal` (the test is
  non-negative, since `φ : W →ᵇ ℝ≥0`).  Stated below with `ℝ≥0∞` tests so that
  it composes with the sandwich verbatim.
* `htight` — the states are tight at `C₀`, quantitatively the subgaussian count
  tails `iidCountLaw_subgaussian`, `iidCountLaw_abs_tail`,
  `iidCountLaw_max_tail` (`FormalDP/Probability/Counts.lean`).
* `hlocal` — segment 2b (local uniformity of the count readout).  Supplier :
  `eventually_forall_le_of_countReadoutChannel`
  (`FormalDP/Papers/PreciseEfficiency/Setup/DPCountChannelLattice.lean`), which
  gives, **for each** `ε' > 0`, **eventually** in `n`, on the lattice points of
  the compact set `C₀`,
  `|∫ φ d(Q n x) − ∫ φ dK_x| ≤ ε'`.  To obtain the `state n`-a.e. form used
  below one only has to drop the lattice restriction, i.e. the stage-`n` state
  law `state n` must be carried by the count lattice — the "shadowing" content
  of the same module.  With `hC₀ : MeasurableSet C₀` (from the supplier's
  `IsCompact C₀`) the supplier therefore gives exactly the two `∀ᶠ n`,
  `∀ᵐ x ∂(state n)` clauses stated below, with the `ℝ≥0∞` test `φ` standing in
  for the supplier's real test `(φ : W →ᵇ ℝ)`.

The proof of the `ℝ≥0∞`-version is entirely library-order theory; the only
sequence-level inputs are `hstate`, `htight` and `hlocal`. -/

section Closure

variable {κ : ℝ} {E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]

/-- **The `ℝ≥0∞`-test form of the random-index composition.**  Under the three
named bridges `hstate`, `htight`, `hlocal` (see the section docstring for the
suppliers), every test `φ : W →ᵇ ℝ≥0` has

`∫⁻ w, φ w ∂(state n ∘ₘ Q n) → ∫⁻ w, φ w ∂(dpExpandingWindowOutputLaw K P₀)`.

This is the content of §1–4 of the section docstring: the sandwich of
`dpCountChannelComposition_upper_le` / `dpCountChannelComposition_lower_le`
passed to `limsup`/`liminf` (`limsup_le_limsup`, `liminf_le_liminf`,
`Filter.Tendsto.limsup_eq`, `Filter.Tendsto.liminf_eq`,
`ENNReal.Tendsto.sub`), then `ε → 0` (`ENNReal.le_of_forall_pos_le_add`) and
`tendsto_of_le_liminf_of_limsup_le`. -/
theorem dpCountChannelComposition_lintegral_tendsto
    (K : ProfileKernel κ E W) (state : ℕ → ProbabilityMeasure E)
    (Q : ℕ → Kernel E W) [∀ n, IsMarkovKernel (Q n)] (P₀ : ProbabilityMeasure E)
    {C₀ : Set E} (hC₀ : MeasurableSet C₀)
    (hstate : ∀ φ : W →ᵇ ℝ≥0, Tendsto
      (fun n => ∫⁻ x, (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ∂(state n : Measure E)) atTop
      (𝓝 (∫⁻ x, (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ∂(P₀ : Measure E))))
    (htight : Tendsto (fun n => (state n : Measure E) C₀ᶜ) atTop (𝓝 0))
    (hlocal : ∀ φ : W →ᵇ ℝ≥0, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      (∀ᶠ n in atTop, ∀ᵐ x ∂(state n : Measure E), x ∈ C₀ →
        (∫⁻ w, (φ w : ℝ≥0∞) ∂(Q n x)) ≤ (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) + ε) ∧
      (∀ᶠ n in atTop, ∀ᵐ x ∂(state n : Measure E), x ∈ C₀ →
        (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ≤ (∫⁻ w, (φ w : ℝ≥0∞) ∂(Q n x)) + ε)) :
    ∀ φ : W →ᵇ ℝ≥0, Tendsto
      (fun n => ∫⁻ w, (φ w : ℝ≥0∞) ∂((state n : Measure E).bind (Q n))) atTop
      (𝓝 (∫⁻ w, (φ w : ℝ≥0∞)
        ∂((dpExpandingWindowOutputLaw K P₀ : ProbabilityMeasure W) : Measure W))) := by
  intro φ
  -- the test `g`, its sup `c = ⨆ w, φ w`, and the three sequences `M`, `N`, `R`
  let g : W → ℝ≥0∞ := fun w => (φ w : ℝ≥0∞)
  let c : ℝ≥0∞ := (⨆ w, φ w : ℝ≥0)
  have hgm : Measurable g := φ.continuous.measurable.coe_nnreal_ennreal
  have hcf : c ≠ ∞ := ENNReal.coe_ne_top
  have hgc : ∀ w, g w ≤ c := fun w =>
    ENNReal.coe_le_coe.mpr (le_ciSup (isCompact_range φ.continuous).bddAbove w)
  let M : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂(state n : Measure E)
  let N : ℕ → ℝ≥0∞ := fun n => ∫⁻ w, g w ∂((state n : Measure E).bind (Q n))
  let R : ℕ → ℝ≥0∞ := fun n => c * (state n : Measure E) C₀ᶜ
  let μout : Measure W := (dpExpandingWindowOutputLaw K P₀ : ProbabilityMeasure W)
  let a : ℝ≥0∞ := ∫⁻ w, g w ∂μout
  -- everything is dominated by the finite constant `c`
  have hM_fibre : ∀ x : E, (∫⁻ w, g w ∂(K.kernel x)) ≤ c := fun x => by
    haveI : IsProbabilityMeasure (K.kernel x) := inferInstance
    calc (∫⁻ w, g w ∂(K.kernel x)) ≤ c * (K.kernel x) univ :=
          dpCountChannelComposition_fibre_le g c hgc x
      _ = c := by rw [measure_univ, mul_one]
  have hMc : ∀ n, M n ≤ c := fun n => by
    calc M n ≤ ∫⁻ _x, c ∂(state n : Measure E) := lintegral_mono hM_fibre
      _ ≤ c := by rw [lintegral_const, measure_univ, mul_one]
  have hRc : ∀ n, R n ≤ c := fun n => by
    calc R n = c * (state n : Measure E) C₀ᶜ := rfl
      _ ≤ c * 1 := by
          gcongr
          exact (measure_mono (subset_univ C₀ᶜ)).trans_eq
            (measure_univ (μ := (state n : Measure E)))
      _ = c := mul_one c
  have hN_eq : ∀ n, N n = ∫⁻ x, (∫⁻ w, g w ∂(Q n x)) ∂(state n : Measure E) := fun n =>
    dpCountChannelComposition_bind_lintegral (state n : Measure E) (Q n)
      (Kernel.aemeasurable (Q n)) g hgm.aemeasurable
  have hNc : ∀ n, N n ≤ c := fun n => by
    rw [hN_eq n]
    calc ∫⁻ x, (∫⁻ w, g w ∂(Q n x)) ∂(state n : Measure E)
        ≤ ∫⁻ _x, c ∂(state n : Measure E) := by
          refine lintegral_mono fun x => ?_
          calc (∫⁻ w, g w ∂(Q n x)) ≤ c * (Q n x) univ :=
                dpCountChannelComposition_fibre_le g c hgc x
            _ = c := by rw [measure_univ, mul_one]
      _ ≤ c := by rw [lintegral_const, measure_univ, mul_one]
  -- the state side converges to `a`, through the output-law `bind` identity
  have hM_tend : Tendsto M atTop (𝓝 a) := by
    rw [show a = ∫⁻ x, (∫⁻ w, g w ∂(K.kernel x)) ∂(P₀ : Measure E) from
      dpCountChannelComposition_outputLaw_lintegral K P₀ g hgm.aemeasurable]
    exact hstate φ
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul htight (Or.inr hcf)
    simpa using h
  -- step 1–3: the sandwich at a fixed `ε = η`, `η > 0`
  have hkey : ∀ η : ℝ≥0, 0 < η →
      limsup N atTop ≤ a + (η : ℝ≥0∞) ∧ a - (η : ℝ≥0∞) ≤ liminf N atTop := by
    intro η hη
    have hε : (η : ℝ≥0∞) ≠ 0 := by
      simp only [ne_eq, ENNReal.coe_eq_zero]
      exact ne_of_gt hη
    obtain ⟨hup, hlo⟩ := hlocal φ (η : ℝ≥0∞) hε
    have hltop : (η : ℝ≥0∞) + 0 ≠ ∞ := by
      rw [add_zero]
      exact ENNReal.coe_ne_top
    -- upper bound: `limsup N ≤ a + η`
    have hup' : ∀ᶠ n in atTop, N n ≤ M n + (η : ℝ≥0∞) + R n := by
      filter_upwards [hup] with n hn
      exact dpCountChannelComposition_upper_le K (Q n) (state n) g hgm c hgc hC₀ hn
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => M n + (η : ℝ≥0∞) + R n) := by
      refine ⟨c + (η : ℝ≥0∞) + c, ?_⟩
      rw [Filter.eventually_map]
      filter_upwards with n
      exact add_le_add (add_le_add (hMc n) le_rfl) (hRc n)
    have h1 : limsup N atTop ≤ limsup (fun n => M n + (η : ℝ≥0∞) + R n) atTop :=
      limsup_le_limsup hup' ⟨0, fun _ _ => zero_le⟩ hbdd
    have hv : Tendsto (fun n => M n + (η : ℝ≥0∞) + R n) atTop (𝓝 (a + (η : ℝ≥0∞) + 0)) :=
      (hM_tend.add tendsto_const_nhds).add hR_tend
    have h2 : limsup N atTop ≤ a + (η : ℝ≥0∞) := by
      rw [Tendsto.limsup_eq hv, add_zero] at h1
      exact h1
    -- lower bound: `a - η ≤ liminf N`
    have hlo' : ∀ᶠ n in atTop, M n - ((η : ℝ≥0∞) + R n) ≤ N n := by
      filter_upwards [hlo] with n hn
      rw [tsub_le_iff_right]
      simpa only [add_assoc] using
        dpCountChannelComposition_lower_le K (Q n) (state n) g hgm c hgc hC₀ hn
    have h4 : liminf (fun n => M n - ((η : ℝ≥0∞) + R n)) atTop ≤ liminf N atTop :=
      liminf_le_liminf hlo'
        ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
        ⟨⊤, fun _ _ => le_top⟩
    have hsub : Tendsto (fun n => M n - ((η : ℝ≥0∞) + R n)) atTop
        (𝓝 (a - ((η : ℝ≥0∞) + 0))) :=
      ENNReal.Tendsto.sub hM_tend (tendsto_const_nhds.add hR_tend) (Or.inr hltop)
    have h3 : a - (η : ℝ≥0∞) ≤ liminf N atTop := by
      calc a - (η : ℝ≥0∞) = a - ((η : ℝ≥0∞) + 0) := by rw [add_zero]
        _ = liminf (fun n => M n - ((η : ℝ≥0∞) + R n)) atTop := (Tendsto.liminf_eq hsub).symm
        _ ≤ liminf N atTop := h4
    exact ⟨h2, h3⟩
  -- step 2: `ε → 0`
  have hsup : limsup N atTop ≤ a :=
    ENNReal.le_of_forall_pos_le_add fun η hη _ => (hkey η hη).1
  have hinf : a ≤ liminf N atTop :=
    ENNReal.le_of_forall_pos_le_add fun η hη _ => by
      have h := (hkey η hη).2
      rwa [tsub_le_iff_right] at h
  -- step 3–4: `Tendsto` for the `ℝ≥0∞` test
  have hb₁ : IsBoundedUnder (· ≤ ·) atTop N :=
    ⟨c, Filter.eventually_map.mpr (Eventually.of_forall hNc)⟩
  have hb₂ : IsBoundedUnder (· ≥ ·) atTop N :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup hb₁ hb₂

/-- **The random-index composition of the count channel output law — the named
target of §1 is proved.**  `dpCountChannelCompositionTarget K state Q P₀` holds
under the three named bridges `hstate`, `htight`, `hlocal` of the section
docstring, whose suppliers are respectively

* `countStateLaw_uniformLipschitzTest_of_local_alternative`
  (`Setup/DPCountStateLimit.lean`, through
  `ProfileKernel.boundedLipschitzLift` and the `ofReal`/`toReal` bridge);
* the subgaussian count tails of `Probability/Counts.lean`;
* `eventually_forall_le_of_countReadoutChannel`
  (`Setup/DPCountChannelLattice.lean`, with the lattice restriction of the
  supplier removed using that `state n` is carried by the count lattice).

The proof is the `ℝ≥0∞`-test statement
`dpCountChannelComposition_lintegral_tendsto` read through
`ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto`, yielding
`dpCountChannelCompositionTarget`. -/
theorem dpCountChannelComposition_target
    (K : ProfileKernel κ E W) (state : ℕ → ProbabilityMeasure E)
    (Q : ℕ → Kernel E W) [∀ n, IsMarkovKernel (Q n)] (P₀ : ProbabilityMeasure E)
    {C₀ : Set E} (hC₀ : MeasurableSet C₀)
    (hstate : ∀ φ : W →ᵇ ℝ≥0, Tendsto
      (fun n => ∫⁻ x, (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ∂(state n : Measure E)) atTop
      (𝓝 (∫⁻ x, (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ∂(P₀ : Measure E))))
    (htight : Tendsto (fun n => (state n : Measure E) C₀ᶜ) atTop (𝓝 0))
    (hlocal : ∀ φ : W →ᵇ ℝ≥0, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      (∀ᶠ n in atTop, ∀ᵐ x ∂(state n : Measure E), x ∈ C₀ →
        (∫⁻ w, (φ w : ℝ≥0∞) ∂(Q n x)) ≤ (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) + ε) ∧
      (∀ᶠ n in atTop, ∀ᵐ x ∂(state n : Measure E), x ∈ C₀ →
        (∫⁻ w, (φ w : ℝ≥0∞) ∂(K.kernel x)) ≤ (∫⁻ w, (φ w : ℝ≥0∞) ∂(Q n x)) + ε)) :
    dpCountChannelCompositionTarget K state Q P₀ := by
  change Tendsto (fun n => ⟨(state n : Measure E).bind (Q n), inferInstance⟩) atTop
    (𝓝 (dpExpandingWindowOutputLaw K P₀))
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro φ
  exact dpCountChannelComposition_lintegral_tendsto K state Q P₀ hC₀ hstate htight hlocal φ

end Closure

end FormalDP

end
