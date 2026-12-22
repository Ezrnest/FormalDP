import FormalDP.PrivateStatistics.DPCountLatticeModulus
import FormalDP.PrivateStatistics.DenseProfileExtension
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# PrivateStatistics / DPFiniteAlphabetCountKernel

Step 2b of `lem:finite-window-count-transfer` (transition regime, `0 < λ < ∞`),
the profile-kernel compactness argument
for the lower bound.

> Regard the laws `Q_{n,a}` as probability measures on the one-point
> compactification `\overline{\R^m}`.  A diagonal extraction on a countable
> dense subset of `E_k`, followed by `eq:multinomial-group-privacy`, gives a
> compactified kernel `K = {K_x : x ∈ E_k}` satisfying the ambient profile.
> […]  The common modulus in `eq:multinomial-channel-modulus` gives its unique
> total-variation-continuous extension to all of `E_k`, which is in particular
> a Borel Markov kernel.  […]  This proves, for every
> `φ ∈ C(\overline{\R^m})` and compact `C_0 ⊂ E_k`,
> `sup_{x_{n,a} ∈ C_0} |∫φ dQ_{n,a} - ∫φ dK_{x_{n,a}}| → 0`.
>   (`eq:count-kernel-local-convergence`)

## What is formalized here

* `FormalDP.eventually_forall_le_of_lattice_shadowing` — the **local uniform
  convergence** `eq:count-kernel-local-convergence` in `ε`-form: for every
  continuous `φ` and compact `C₀`, eventually every stage-`n` lattice point in
  `C₀` has its `φ`-integral within `ε` of the limit kernel.  This is the
  manuscript's “fixed `C₀`, `η`-net, lattice approximations to the finitely
  many net points, first `n → ∞`, then `η ↓ 0`” argument.  Uniformity over `C₀`
  comes from the *finite* `η`-net produced by `IsCompact.elim_finite_subcover`
  and from the common modulus `Ω`; no compactness of the output space is used
  in this step.
* `FormalDP.tendsto_sSup_uniform_integral_sub_of_lattice_shadowing` — the same
  statement in supremum form, matching the manuscript's `sup_{x_{n,a} ∈ C₀}`.
* `FormalDP.eq_of_eq_on_dense_of_modulus` — **uniqueness of the TV-continuous
  extension**: two probability-measure families that share a modulus `Ω` with
  `Ω → 0` at `0` and agree on a dense set are equal everywhere.  This is the
  manuscript's “gives its *unique* total-variation-continuous extension”.
* `FormalDP.eq_of_profileKernel_of_denseLaws` — the same uniqueness for the
  project's `ProfileKernel` interface, i.e. “which is in particular a Borel
  Markov kernel”: the Borel Markov kernel produced by
  `exists_unique_profileKernel_of_denseLaws`
  (`PrivateStatistics/DenseProfileExtension.lean`, manuscript
  `lem:dense-profile-extension`) is the only `ω_κ`-continuous extension of the
  dense laws.
* `FormalDP.CountLatticeShadowing` gives the count-lattice approximation,
  “the count lattices are asymptotically dense in `E_k`, uniformly on compact
  sets”, as an explicitly named hypothesis, together with the specialization
  `FormalDP.eventually_forall_le_of_countLatticeShadowing` of the main theorem.
* `FormalDP.countChannelModulus_monoOn`, `FormalDP.countChannelModulus_zero`,
  `FormalDP.countChannelModulus_continuous`, `FormalDP.dpProfileOmega_monoOn`,
  `FormalDP.dpProfileOmega_zero`, `FormalDP.dpProfileOmega_continuous` and
  `FormalDP.dpProfileOmega_le_countChannelModulus` — the two moduli of the
  manuscript (`eq:multinomial-channel-modulus` and the limiting profile
  `ω_κ = dpProfileOmega κ`) satisfy the three hypotheses imposed on `Ω` below,
  and `ω_κ ≤ Ω` on `0 ≤ κ ≤ 1`.  Hence a *single* modulus serves both the
  finite-`n` laws and the limit kernel, which is exactly what the manuscript's
  “common modulus” phrase requires.

## Where the layer boundary is

Everything is stated for an abstract pseudo-metric input space `E` with
`[MeasurableSpace E]` and an abstract output space `Z`.  The concrete `E_k`
(count vectors `γ_n (a - nπ₀)` with the half-`L¹` norm) is *not* imported: it
would need the `Papers` layer, which the shared libraries may not import.  The
intended instantiation is `E := FormalDP.CountChannelVector X`, whose metric is
literally the manuscript's `‖·‖_{E_k}` on centered count vectors
(`CountChannelVector.dist_eq_halfL1`, in
`Papers/PreciseEfficiency/UpperBounds/DP/CountChannelRelease.lean`).

## What is *not* here

The diagonal extraction itself (step 2a) and the ambient-profile closure live in
`PrivateStatistics/DPConditionalCount.lean` and
`PrivateStatistics/CompactProfileSelection.lean`; this file consumes them only
through the abstract hypotheses `hD`, `hconv` and `hKmod`.  The
`x_{n,a}`-indexing, i.e. the identification of the abstract `Q n x` with the
count-readout law at the lattice point `x`, is the named hypothesis `hzA`/`hz`
below (and `CountLatticeShadowing`), not a construction.  See the final section
of this file's companion report for the exact residual gap.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace FormalDP

/-! ## A. Two elementary consequences of event total variation -/

/-- A bounded continuous test has integral difference bounded by its oscillation
times the event total variation.  This is the quantitative form of
`integral_sub_le_probabilityTV_of_bounds` needed to turn a TV modulus into a
statement about the integrals of `eq:count-kernel-local-convergence`. -/
theorem abs_integral_sub_le_probabilityTV_bdd
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : Z →ᵇ ℝ) :
    |(∫ w, φ w ∂P) - ∫ w, φ w ∂Q| ≤ 2 * ‖φ‖ * (probabilityTV P Q).toReal := by
  have h1 := integral_sub_le_probabilityTV_of_bounds P Q (φ : Z → ℝ)
    φ.continuous.measurable (-‖φ‖) ‖φ‖ (fun w => φ.neg_norm_le_apply w)
    (fun w => φ.apply_le_norm w)
  have h2 := integral_sub_le_probabilityTV_of_bounds Q P (φ : Z → ℝ)
    φ.continuous.measurable (-‖φ‖) ‖φ‖ (fun w => φ.neg_norm_le_apply w)
    (fun w => φ.apply_le_norm w)
  have hw : ‖φ‖ - -‖φ‖ = 2 * ‖φ‖ := by ring
  rw [hw] at h1 h2
  rw [probabilityTV_symm] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Equal probability measures have zero event total variation.  This is
`probabilityTV_self` transported along an equality of measures; it is stated for
explicit `Measure` arguments so that no type-class instance has to be rewritten
(which is what blocks a direct `rw` on `probabilityTV`). -/
theorem probabilityTV_eq_zero_of_measure_eq
    {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P = Q) :
    probabilityTV P Q = 0 := by
  rw [probabilityTV]
  refine le_antisymm (iSup_le fun A => iSup_le fun hA => ?_) bot_le
  rw [h, sub_self, abs_zero]
  simp only [ENNReal.ofReal_zero, le_refl]

/-- Event total variation zero forces equality of the two probability measures.
-/
theorem measure_eq_of_probabilityTV_eq_zero
    {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : probabilityTV P Q = 0) : P = Q := by
  apply Measure.ext
  intro A hA
  have hzero₁ : ENNReal.ofReal |P.real A - Q.real A| = 0 :=
    le_antisymm ((probabilityTV_event_le P Q A hA).trans_eq h) bot_le
  have hzero : |P.real A - Q.real A| = 0 :=
    le_antisymm ((ENNReal.ofReal_eq_zero).mp hzero₁) (abs_nonneg _)
  have hreal : P.real A = Q.real A := by
    have := abs_eq_zero.mp hzero
    linarith
  show P A = Q A
  have hreal' : (P A).toReal = (Q A).toReal := hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A),
    ← ENNReal.ofReal_toReal (measure_ne_top Q A)]
  exact congrArg ENNReal.ofReal hreal'

/-! ## B. Uniqueness of the total-variation-continuous extension

The manuscript's phrase “the common modulus in `eq:multinomial-channel-modulus`
gives its unique total-variation-continuous extension to all of `E_k`” is the
combination of (i) an existence statement on the dense set — supplied elsewhere,
see `exists_unique_profileKernel_of_denseLaws` — and (ii) the uniqueness below,
which needs only the modulus and density. -/

/-- **Two `Ω`-continuous probability-measure families agreeing on a dense set are
equal.**  Only the modulus `Ω` and the hypothesis `Ω → 0` at the origin are
used: no compactness of the output space, no profile inequality and no Markov
structure is needed. -/
theorem eq_of_eq_on_dense_of_modulus
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace Z]
    (Ω : ℝ → ℝ) (hΩ : Tendsto Ω (𝓝 0) (𝓝 0))
    {D : Set E} (hD : Dense D)
    (K L : E → ProbabilityMeasure Z)
    (hK : ∀ x y, probabilityTV (K x : Measure Z) (K y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (hL : ∀ x y, probabilityTV (L x : Measure Z) (L y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (hEq : ∀ d ∈ D, K d = L d) : K = L := by
  funext x
  refine Subtype.ext ?_
  haveI : IsProbabilityMeasure (K x : Measure Z) := (K x).2
  haveI : IsProbabilityMeasure (L x : Measure Z) := (L x).2
  refine measure_eq_of_probabilityTV_eq_zero (K x : Measure Z) (L x : Measure Z) ?_
  obtain ⟨u, hu⟩ := denseInput_exists_sequence hD x
  have hux : Tendsto (fun n => ((u n : E))) atTop (𝓝 x) := hu
  have hdist : Tendsto (fun n => dist x ((u n : E))) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (x, ((u n : E)))) atTop (𝓝 (x, x)) :=
      tendsto_const_nhds.prodMk_nhds hux
    have h := (continuous_dist.tendsto (x, x)).comp hpair
    simpa [Function.comp_def, dist_self] using h
  have hΩd : Tendsto (fun n => Ω (dist x ((u n : E)))) atTop (𝓝 0) := by
    have h := hΩ.comp hdist
    simpa [Function.comp_def] using h
  have hof : Tendsto (fun n => ENNReal.ofReal (Ω (dist x ((u n : E))))) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hΩd
    simpa [Function.comp_def] using h
  have hsum : Tendsto
      (fun n => ENNReal.ofReal (Ω (dist x ((u n : E))))
        + ENNReal.ofReal (Ω (dist x ((u n : E))))) atTop (𝓝 0) := by
    simpa using hof.add hof
  have hle0 : probabilityTV (K x : Measure Z) (L x) ≤ 0 := by
    refine ge_of_tendsto' hsum (fun n => ?_)
    have h1 : probabilityTV (K x : Measure Z) (K (u n : E))
        ≤ ENNReal.ofReal (Ω (dist x ((u n : E)))) := hK x (u n : E)
    have h2 : probabilityTV (K ((u n : E)) : Measure Z) (L ((u n : E))) ≤ 0 := by
      have heq : (K ((u n : E)) : Measure Z) = (L ((u n : E)) : Measure Z) :=
        congrArg (fun P : ProbabilityMeasure Z => (P : Measure Z)) (hEq ((u n : E)) (u n).2)
      rw [probabilityTV_eq_zero_of_measure_eq _ _ heq]
    have h3 : probabilityTV (L ((u n : E)) : Measure Z) (L x)
        ≤ ENNReal.ofReal (Ω (dist ((u n : E)) x)) := hL (u n : E) x
    calc probabilityTV (K x : Measure Z) (L x)
        ≤ probabilityTV (K x : Measure Z) (K ((u n : E)))
            + probabilityTV (K ((u n : E)) : Measure Z) (L x) :=
          probabilityTV_triangle _ _ _
      _ ≤ probabilityTV (K x : Measure Z) (K ((u n : E)))
            + (probabilityTV (K ((u n : E)) : Measure Z) (L ((u n : E)))
              + probabilityTV (L ((u n : E)) : Measure Z) (L x)) :=
          add_le_add le_rfl (probabilityTV_triangle _ _ _)
      _ ≤ ENNReal.ofReal (Ω (dist x ((u n : E))))
            + (0 + ENNReal.ofReal (Ω (dist ((u n : E)) x))) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = ENNReal.ofReal (Ω (dist x ((u n : E))))
            + ENNReal.ofReal (Ω (dist x ((u n : E)))) := by
          rw [dist_comm]
          simp
  exact le_antisymm hle0 bot_le

/-- **The Borel Markov kernel produced by `lem:dense-profile-extension` is the
only `ω_κ`-continuous extension of the dense laws.**  This is the manuscript's
“unique total-variation-continuous extension to all of `E_k`, which is in
particular a Borel Markov kernel”.

Here `ω_κ = dpProfileOmega κ` is the profile's own modulus, supplied by
`ProfileKernel.probabilityTV_le_profileOmega`; the companion lemma
`dpProfileOmega_le_countChannelModulus` shows that the count-channel modulus of
`eq:multinomial-channel-modulus` dominates it, so the uniqueness statement also
holds with `Ω` in place of `ω_κ`. -/
theorem eq_of_profileKernel_of_denseLaws
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Z]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ E Z) (L : E → ProbabilityMeasure Z)
    (hL : ∀ x y, probabilityTV (L x : Measure Z) (L y) ≤
      ENNReal.ofReal (dpProfileOmega κ (dist x y)))
    {D : Set E} (hD : Dense D)
    (hEq : ∀ d ∈ D, (L d : Measure Z) = K.kernel d) :
    ∀ d : E, (L d : Measure Z) = K.kernel d := by
  have hΩ0 : dpProfileOmega κ 0 = 0 := by simp [dpProfileOmega, dpProfilePhi_zero]
  have hΩ : Tendsto (fun d => dpProfileOmega κ d) (𝓝 0) (𝓝 0) := by
    have h := (dpProfileOmega_continuous κ).tendsto 0
    simpa [hΩ0] using h
  have hKmod : ∀ x y : E, probabilityTV
      ((⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure Z) : Measure Z)
      ((⟨K.kernel y, inferInstance⟩ : ProbabilityMeasure Z) : Measure Z) ≤
      ENNReal.ofReal (dpProfileOmega κ (dist x y)) :=
    fun x y => K.probabilityTV_le_profileOmega hκ hκ1 x y
  have heq := eq_of_eq_on_dense_of_modulus (fun d => dpProfileOmega κ d) hΩ hD
    (fun x => (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure Z)) L hKmod hL
    (fun d hd => Subtype.ext (hEq d hd).symm)
  intro d
  exact (congrArg (fun P : ProbabilityMeasure Z => (P : Measure Z)) (congrFun heq d)).symm

/-! ## C. Local uniform convergence (`eq:count-kernel-local-convergence`)

The hypotheses are exactly the manuscript's proof data.

* `hzA`/`hz`: the stage-`n` lattice points shadow the dense set `D` used in the
  diagonal extraction, *uniformly over every finite subset of `D`*. This
  permits a simultaneous choice of lattice approximations to finitely many
  net points.
* `hconv`: convergence of the compactified laws at those lattice
  approximations — the output of step 2a, supplied elsewhere (e.g. by
  `exists_common_conditional_count_profile_subseq_dense_kernel`).
* `hQmod`: the common modulus `Ω` for the finite-`n` laws, i.e.
  `eq:multinomial-channel-modulus`.
* `hKmod`: the same modulus for the limit kernel, i.e. “after passage to the
  limit”.

The hypotheses on `Ω` (`Ω 0 = 0`, continuity at `0`, monotonicity on `[0,∞)`)
are the minimal form in which “the count lattices are asymptotically dense …
uniformly on compact sets” can be consumed. -/

/-- **`eq:count-kernel-local-convergence`, `ε`-form.**

For every bounded continuous test `φ` and compact `C₀ ⊆ E`, eventually every
stage-`n` lattice point lying in `C₀` has its `φ`-integral within `ε` of the
limit kernel.  The proof is the manuscript's: fix a finite `η`-net of `C₀` drawn
from `D`, replace its points by stage-`n` lattice approximations, use
convergence there, and let the common modulus control both the passage from an
arbitrary lattice point of `C₀` to its nearest net point and the limit
counterpart; then let `η ↓ 0`. -/
theorem eventually_forall_le_of_lattice_shadowing
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Ω : ℝ → ℝ) (hΩ0 : Ω 0 = 0) (hΩc : ContinuousAt Ω 0)
    (hΩmono : MonotoneOn Ω (Set.Ici 0))
    {D : Set E} (hD : Dense D)
    (A : ℕ → Set E) (z : ℕ → E → E) (Q : ℕ → E → ProbabilityMeasure Z)
    (K : E → ProbabilityMeasure Z)
    (hzA : ∀ n d, d ∈ D → z n d ∈ A n)
    (hz : ∀ (F : Finset E), ↑F ⊆ D → ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ F, dist (z n d) d ≤ η)
    (hconv : ∀ d ∈ D, Tendsto (fun n => Q n (z n d)) atTop (𝓝 (K d)))
    (hQmod : ∀ n x y, x ∈ A n → y ∈ A n →
      probabilityTV (Q n x : Measure Z) (Q n y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (hKmod : ∀ x y, probabilityTV (K x : Measure Z) (K y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (φ : Z →ᵇ ℝ) {C₀ : Set E} (hC₀ : IsCompact C₀) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n ∩ C₀,
      |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)| ≤ ε := by
  classical
  intro ε hε
  by_cases hφ0 : φ = 0
  · filter_upwards [] with n x _
    have hz : (∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z) = 0 := by
      rw [hφ0]
      simp
    rw [hz]
    simpa using hε.le
  have hnorm : 0 < ‖φ‖ :=
    lt_of_le_of_ne (norm_nonneg φ) (fun h => hφ0 (norm_eq_zero.mp h.symm))
  -- `Ω` is nonnegative on the nonnegative half-line, and tends to `0` at `0`.
  have hΩnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Ω t := by
    intro t ht
    have h := hΩmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rwa [hΩ0] at h
  have hΩtend : Tendsto Ω (𝓝 0) (𝓝 0) := by
    have h := hΩc
    rw [ContinuousAt] at h
    simpa [hΩ0] using h
  set c : ℝ := 2 * ‖φ‖ with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  set δ : ℝ := ε / (4 * c) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  -- the net radius `η`
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), Ω t < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hΩtend δ hδpos] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact lt_of_le_of_lt (le_abs_self _) ht
  obtain ⟨η₀, hη₀pos, hη₀⟩ := Metric.eventually_nhds_iff.mp hsmall
  set η : ℝ := η₀ / 3 with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hη₀' : dist η 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hηpos, hηdef]
    linarith
  have hΩη : Ω η < δ := hη₀ hη₀'
  have hΩ2η : Ω (2 * η) < δ := by
    refine hη₀ ?_
    have hpos : (0 : ℝ) < 2 * η := by rw [hηdef]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos, hηdef]
    linarith
  have hmain_bound : c * (Ω (2 * η) + Ω η) ≤ ε / 2 := by
    have h1 : Ω (2 * η) + Ω η ≤ 2 * δ := by linarith
    calc c * (Ω (2 * η) + Ω η) ≤ c * (2 * δ) :=
          mul_le_mul_of_nonneg_left h1 hcpos.le
      _ = ε / 2 := by
          rw [hδdef]
          field_simp
          ring
  -- a finite `η`-net of `C₀` drawn from `D`
  have hcover : C₀ ⊆ ⋃ d : D, Metric.ball (d : E) η := by
    intro x _
    obtain ⟨d, hdD, hdist⟩ := hD.exists_dist_lt x hηpos
    exact Set.mem_iUnion.mpr ⟨⟨d, hdD⟩, hdist⟩
  obtain ⟨F, hF⟩ := hC₀.elim_finite_subcover (fun d : D => Metric.ball (d : E) η)
    (fun _ => Metric.isOpen_ball) hcover
  have hFsub : ((F.image Subtype.val : Finset E) : Set E) ⊆ D := by
    intro e he
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact d.2
  have hzsmall : ∀ᶠ n in atTop, ∀ d ∈ F, dist (z n (d : E)) (d : E) ≤ η := by
    filter_upwards [hz (F.image Subtype.val) hFsub η hηpos] with n hn d hd
    exact hn (d : E) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  have hconvF : ∀ᶠ n in atTop, ∀ d ∈ F,
      |(∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z))
        - ∫ w, φ w ∂(K (d : E) : Measure Z)| ≤ ε / 2 := by
    rw [Finset.eventually_all]
    intro d _
    have hlim := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hconv (d : E) d.2)) φ
    have hlt := (Metric.tendsto_nhds.mp hlim) (ε / 2) (by linarith)
    filter_upwards [hlt] with n hn
    rw [Real.dist_eq] at hn
    exact le_of_lt hn
  filter_upwards [hzsmall, hconvF] with n hzn hconvn
  intro x hx
  obtain ⟨hxA, hxC⟩ := hx
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (hF hxC)
  obtain ⟨hdF, hxd⟩ := Set.mem_iUnion.mp hd
  have hxd' : dist x (d : E) < η := Metric.mem_ball.mp hxd
  have hzd : dist (d : E) (z n (d : E)) ≤ η := by
    rw [dist_comm]
    exact hzn d hdF
  have hdx : dist x (z n (d : E)) ≤ 2 * η := by
    have h := dist_triangle x (d : E) (z n (d : E))
    linarith [hxd'.le, hzd]
  -- the three pieces of the telescope, bounded by the common modulus
  have hQtv : (probabilityTV (Q n x : Measure Z) (Q n (z n (d : E)))).toReal ≤ Ω (2 * η) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hQmod n x (z n (d : E)) hxA (hzA n (d : E) d.2))
    rw [ENNReal.toReal_ofReal (hΩnn _ (by positivity))] at h
    exact h.trans (hΩmono (Set.mem_Ici.mpr dist_nonneg)
      (Set.mem_Ici.mpr (by positivity)) hdx)
  have hKtv : (probabilityTV (K (d : E) : Measure Z) (K x)).toReal ≤ Ω η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKmod (d : E) x)
    rw [ENNReal.toReal_ofReal (hΩnn _ dist_nonneg)] at h
    exact h.trans (hΩmono (Set.mem_Ici.mpr dist_nonneg)
      (Set.mem_Ici.mpr hηpos.le) (by rw [dist_comm]; exact hxd'.le))
  have hQb := abs_integral_sub_le_probabilityTV_bdd
    (Q n x : Measure Z) (Q n (z n (d : E)) : Measure Z) φ
  have hKb := abs_integral_sub_le_probabilityTV_bdd
    (K (d : E) : Measure Z) (K x : Measure Z) φ
  have hQb' : |(∫ w, φ w ∂(Q n x : Measure Z))
      - ∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z)| ≤ c * Ω (2 * η) := by
    refine hQb.trans ?_
    rw [hcdef]
    exact mul_le_mul_of_nonneg_left hQtv (by positivity)
  have hKb' : |(∫ w, φ w ∂(K (d : E) : Measure Z))
      - ∫ w, φ w ∂(K x : Measure Z)| ≤ c * Ω η := by
    refine hKb.trans ?_
    rw [hcdef]
    exact mul_le_mul_of_nonneg_left hKtv (by positivity)
  have hsplit : |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)| ≤
      |(∫ w, φ w ∂(Q n x : Measure Z))
          - ∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z)|
        + |(∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z))
            - ∫ w, φ w ∂(K (d : E) : Measure Z)|
        + |(∫ w, φ w ∂(K (d : E) : Measure Z))
            - ∫ w, φ w ∂(K x : Measure Z)| := by
    have heq : (∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z) =
        ((∫ w, φ w ∂(Q n x : Measure Z))
            - ∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z))
          + ((∫ w, φ w ∂(Q n (z n (d : E)) : Measure Z))
            - ∫ w, φ w ∂(K (d : E) : Measure Z))
          + ((∫ w, φ w ∂(K (d : E) : Measure Z))
            - ∫ w, φ w ∂(K x : Measure Z)) := by ring
    rw [heq]
    exact abs_add_three _ _ _
  calc |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)|
      ≤ c * Ω (2 * η) + ε / 2 + c * Ω η := by linarith [hsplit, hQb', hKb', hconvn d hdF]
    _ = c * (Ω (2 * η) + Ω η) + ε / 2 := by ring
    _ ≤ ε / 2 + ε / 2 := by linarith [hmain_bound]
    _ = ε := by ring

/-- **`eq:count-kernel-local-convergence` in supremum form**, matching the
manuscript's `sup_{x_{n,a} ∈ C₀}`. -/
theorem tendsto_sSup_uniform_integral_sub_of_lattice_shadowing
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Ω : ℝ → ℝ) (hΩ0 : Ω 0 = 0) (hΩc : ContinuousAt Ω 0)
    (hΩmono : MonotoneOn Ω (Set.Ici 0))
    {D : Set E} (hD : Dense D)
    (A : ℕ → Set E) (z : ℕ → E → E) (Q : ℕ → E → ProbabilityMeasure Z)
    (K : E → ProbabilityMeasure Z)
    (hzA : ∀ n d, d ∈ D → z n d ∈ A n)
    (hz : ∀ (F : Finset E), ↑F ⊆ D → ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ F, dist (z n d) d ≤ η)
    (hconv : ∀ d ∈ D, Tendsto (fun n => Q n (z n d)) atTop (𝓝 (K d)))
    (hQmod : ∀ n x y, x ∈ A n → y ∈ A n →
      probabilityTV (Q n x : Measure Z) (Q n y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (hKmod : ∀ x y, probabilityTV (K x : Measure Z) (K y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (φ : Z →ᵇ ℝ) {C₀ : Set E} (hC₀ : IsCompact C₀) :
    Tendsto (fun n => sSup ((fun x =>
        |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)|)
        '' (A n ∩ C₀))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_forall_le_of_lattice_shadowing Ω hΩ0 hΩc hΩmono hD A z Q K
      hzA hz hconv hQmod hKmod φ hC₀ (ε / 2) hhalf)
  refine ⟨N, fun n hn => ?_⟩
  have hnb := hN n hn
  rw [Real.dist_eq, sub_zero]
  set S : Set ℝ := (fun x =>
    |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)|) '' (A n ∩ C₀)
    with hS
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨ε / 2, fun b hb => by
      obtain ⟨x, hx, rfl⟩ := hb
      exact hnb x hx⟩
    have hle : sSup S ≤ ε / 2 := csSup_le hne fun b hb => by
      obtain ⟨x, hx, rfl⟩ := hb
      exact hnb x hx
    have hge : 0 ≤ sSup S := by
      obtain ⟨b, hb⟩ := hne
      have hb0 : 0 ≤ b := by
        obtain ⟨x, hx, rfl⟩ := hb
        exact abs_nonneg _
      exact hb0.trans (le_csSup hbdd hb)
    rw [abs_of_nonneg hge]
    linarith
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Real.sSup_empty, abs_zero]
    exact hε

/-! ## D. The count-lattice hypothesis, and the two manuscript moduli -/

/-- **The count lattices are asymptotically dense in `E`, uniformly on compact
sets** as used in `lem:finite-window-count-transfer`.

> Because `π₀` is in the simplex interior, `γ_n → 0`, and `nγ_n → ∞`, the count
> lattices are asymptotically dense in `E_k`, uniformly on compact sets.

`lattice n` is the stage-`n` count lattice, i.e. the set of scaled centered
count vectors `x_{n,a} = γ_n(a - nπ₀)` with `a ∈ A_n = {a : 1ᵀa = n}`, and
`shadow n x` is the lattice point chosen to shadow `x`.  The field
`uniform_dense` is the formal content of “uniformly on compact sets”; it is the
only place where `γ_n → 0` and `nγ_n → ∞` and the interiority of `π₀` enter the
proof of `eq:count-kernel-local-convergence`. -/
structure CountLatticeShadowing (E : Type*) [PseudoMetricSpace E] where
  /-- The stage-`n` count lattice as a subset of the input space. -/
  lattice : ℕ → Set E
  /-- The lattice point shadowing each input point at stage `n`. -/
  shadow : ℕ → E → E
  /-- The shadow really is a lattice point. -/
  mem_shadow : ∀ n x, shadow n x ∈ lattice n
  /-- Uniform asymptotic density on compact sets. -/
  uniform_dense : ∀ C₀ : Set E, IsCompact C₀ → ∀ η > 0,
    ∀ᶠ n in atTop, ∀ x ∈ C₀, dist (shadow n x) x ≤ η

/-- The finite-net form of `CountLatticeShadowing.uniform_dense`, which is the
shape consumed by `eventually_forall_le_of_lattice_shadowing`. -/
theorem CountLatticeShadowing.shadow_finset_le
    {E : Type*} [PseudoMetricSpace E] (S : CountLatticeShadowing E)
    (F : Finset E) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ d ∈ F, dist (S.shadow n d) d ≤ η := by
  have hcomp : IsCompact (↑F : Set E) := F.finite_toSet.isCompact
  filter_upwards [S.uniform_dense ↑F hcomp η hη] with n hn d hd
  exact hn d hd

/-- **`eq:count-kernel-local-convergence` under the manuscript's lattice
hypothesis.**  Same statement as `eventually_forall_le_of_lattice_shadowing`
with `A := S.lattice` and `z := S.shadow`, so that the shadowing is exactly the
named density input `CountLatticeShadowing`. -/
theorem eventually_forall_le_of_countLatticeShadowing
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Ω : ℝ → ℝ) (hΩ0 : Ω 0 = 0) (hΩc : ContinuousAt Ω 0)
    (hΩmono : MonotoneOn Ω (Set.Ici 0))
    (S : CountLatticeShadowing E) {D : Set E} (hD : Dense D)
    (Q : ℕ → E → ProbabilityMeasure Z) (K : E → ProbabilityMeasure Z)
    (hconv : ∀ d ∈ D, Tendsto (fun n => Q n (S.shadow n d)) atTop (𝓝 (K d)))
    (hQmod : ∀ n x y, x ∈ S.lattice n → y ∈ S.lattice n →
      probabilityTV (Q n x : Measure Z) (Q n y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (hKmod : ∀ x y, probabilityTV (K x : Measure Z) (K y) ≤ ENNReal.ofReal (Ω (dist x y)))
    (φ : Z →ᵇ ℝ) {C₀ : Set E} (hC₀ : IsCompact C₀) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S.lattice n ∩ C₀,
      |(∫ w, φ w ∂(Q n x : Measure Z)) - ∫ w, φ w ∂(K x : Measure Z)| ≤ ε :=
  eventually_forall_le_of_lattice_shadowing Ω hΩ0 hΩc hΩmono hD S.lattice S.shadow
    Q K (fun _ _ _ => S.mem_shadow _ _)
    (fun F _ _ hη => S.shadow_finset_le F hη) hconv hQmod hKmod φ hC₀

/-- `Ω` of `eq:multinomial-channel-modulus` vanishes at the origin. -/
theorem countChannelModulus_zero : countChannelModulus 0 = 0 := by
  simp [countChannelModulus]

/-- `Ω` of `eq:multinomial-channel-modulus` is continuous. -/
theorem countChannelModulus_continuous : Continuous countChannelModulus := by
  unfold countChannelModulus
  fun_prop

/-- `Ω` of `eq:multinomial-channel-modulus` is monotone on `[0, ∞)`. -/
theorem countChannelModulus_monoOn : MonotoneOn countChannelModulus (Set.Ici 0) := by
  intro d hd e he hde
  have hg : Real.exp (2 * d) - 1 + d * Real.exp (2 * d)
      ≤ Real.exp (2 * e) - 1 + e * Real.exp (2 * e) := by
    have hexp : Real.exp (2 * d) ≤ Real.exp (2 * e) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdexp : d * Real.exp (2 * d) ≤ e * Real.exp (2 * e) :=
      mul_le_mul hde hexp (Real.exp_pos _).le he
    linarith
  unfold countChannelModulus
  exact min_le_min le_rfl hg

/-- The limiting profile modulus `ω_κ = dpProfileOmega κ` vanishes at the
origin. -/
theorem dpProfileOmega_zero (κ : ℝ) : dpProfileOmega κ 0 = 0 := by
  simp [dpProfileOmega, dpProfilePhi_zero]

/-- The limiting profile modulus `ω_κ = dpProfileOmega κ` is continuous. -/
theorem dpProfileOmega_continuousAt (κ : ℝ) : ContinuousAt (fun d => dpProfileOmega κ d) 0 :=
  (dpProfileOmega_continuous κ).continuousAt

/-- The limiting profile modulus `ω_κ = dpProfileOmega κ` is monotone on
`[0, ∞)` for `0 ≤ κ`. -/
theorem dpProfileOmega_monoOn {κ : ℝ} (hκ : 0 ≤ κ) :
    MonotoneOn (fun d => dpProfileOmega κ d) (Set.Ici 0) := by
  intro d hd e _ hde
  exact dpProfileOmega_mono hκ hd hde

/-- **The two moduli of the manuscript are compatible.**  On `0 ≤ κ ≤ 1` the
limiting profile modulus `ω_κ = dpProfileOmega κ` is dominated by the
finite-`n` channel modulus `Ω = countChannelModulus` of
`eq:multinomial-channel-modulus`.  Hence a *single* modulus serves both sides of
`eq:count-kernel-local-convergence`, which is exactly the manuscript's
“common modulus” phrase. -/
theorem dpProfileOmega_le_countChannelModulus {κ d : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    dpProfileOmega κ d ≤ countChannelModulus d := by
  have hphi : dpProfilePhi κ d ≤ Real.exp (2 * d) - 1 + d * Real.exp (2 * d) := by
    have h1 : dpProfilePhi κ d ≤ d * Real.exp (κ * (2 * d)) :=
      dpProfilePhi_le_linear hκ0 (by linarith) hd (by linarith)
    have h2 : Real.exp (κ * (2 * d)) ≤ Real.exp (2 * d) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : d * Real.exp (2 * d) ≤ Real.exp (2 * d) - 1 + d * Real.exp (2 * d) := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 2 * d by linarith)
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hd).trans h3)
  unfold dpProfileOmega countChannelModulus
  exact min_le_min le_rfl hphi

end FormalDP
