import FormalDP.Papers.PreciseEfficiency.Setup.DPProfileMixtureShifted
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelLattice
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelRelease
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramTargetReconstruction
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / CountChannelReleaseRisk

The **risk half** of `lem:finite-window-count-transfer` (transition regime
`0 < λ < ∞`) uses the calibrated count release.
The privacy argument appears in
`CountChannelRelease.lean`.

> Choose a closed `W`-ball `𝓑_H` containing `{Jh : h ∈ H}` in its interior, and
> let `Π_H` be its metric projection.  For all sufficiently large `n`, the ball
> also contains `{w_n(h) : h ∈ H}`.  Define the estimator on the original scale
> by `ψ̂_n = ψ(θ₀) + σ_n Π_H(Z_n)`.  […]  Since `η_n/γ_n → 1`, the state
> convergence in `eq:multinomial-state-limit`, the profile TV modulus, and
> bounded convergence transfer the risk of the projected release to the
> Gaussian mixture uniformly on `H`.

## The three blocks

1. **Recalibration of the kernel input (`η_n/γ_n → 1`).**
   `H_n = η_n (C_n − n π₀)` and `γ_n (C_n − n π₀)` differ by the scalar
   `η_n/γ_n`.  This is formalized exactly: `countChannelQuery_eq_smul_one`,
   `countChannelQuery_eq_ratio_smul`, and the `E_k`-distance identities
   `dist_countChannelQuery_scaled` (dataset level) and
   `dist_countChannelLatticePoint_scaled` (lattice level), whose right-hand
   side is the manuscript's `|η_n/γ_n − 1| · γ_n · ½‖a − nπ₀‖₁`.  The profile
   TV modulus then squeezes the difference: `ProfileKernel.integral_test_…`
   (input continuity), `countChannelModulus_tendsto_zero` and
   `countChannelModulus_mul_sub_one_tendsto_zero` (the modulus of
   `eq:multinomial-channel-modulus` at a vanishing argument), plus
   `dpCalibratedEta_div_dpGamma_tendsto_one` (`η_n/γ_n → 1` itself, from
   `Setup/DPScales.lean`).

2. **Consumption of the mixture identification.**  The state-to-mixture weld of
   `Setup/DPProfileMixtureShifted.lean` (declaration
   `profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_lambda`, the
   paper shape with `h` free) is *used as input*, never re-proved:
   `countChannelRelease_outputLaw_tendsto_of_state`,
   `gaussianKernelOutputMixture_integral_tendsto` (bounded continuous tests) and
   `gaussianKernelOutputMixture_profileRisk_tendsto` (nonnegative bounded
   continuous losses, `profileRisk` form).  The limit object is literally the
   manuscript's `∫_{E_k} K_x N_k(√(1+λ)Bh, λΣ_{π₀})(dx)`, i.e.
   `eq:gaussian-kernel-output-mixture`.

3. **Projection and bounded convergence.**  `Π_H` is the loss-weighted radial
   clip `weightedRadialClip W θ₀ ρ`:
   * `countChannelProjection_no_loss_increase` — `Π_H` does not increase loss at
     the normalized true targets;
   * `countChannelProjection_loss_uniform_bound` — the projected loss is
     uniformly bounded by `4ρ²`;
   * `eventually_weightedNorm_le_of_uniform_margin` — the explicit statement
     “a closed `W`-ball containing `{Jh}` in its interior (uniform margin `η`)
     also contains `{w_n(h)}` for all sufficiently large `n`”;
   * `abs_projectedInner_sub_le` and the main theorem
     `countChannelRelease_projectedRisk_le_of_outputWeak`: the bounded
     convergence step, giving
     `limsup_n E ‖Π_H(Z_n) − w_n(h)‖²_W ≤ E ‖Π_H(Z) − J h‖²_W` at the level of
     the Gaussian mixture, for every `ε > 0`.

`Π_H` is modelled by the radial clip rather than by a metric projection onto a
closed convex ball; `weightedRadialClip_radius` records that its output stays in
the `W`-ball, and the two halves `quadraticLoss_weightedRadialClip_le` /
`_bound` of `eq:fixed-kernel-projection-bound`
(`PrivateStatistics/Risk/Minimax.lean`) are exactly the two projection
properties the manuscript uses.

## The `E_k` reading

Exactly as documented in `CountChannelRelease.lean` and
`PrivateStatistics/DPCountLatticeModulus.lean`, the half-`L¹` metric of
`CountChannelVector X` is the *local stand-in* for the manuscript's `E_k` norm
and its identification with the Euclidean `E d` carrying the state limit is
recorded in comments rather than formalized (the two files live on opposite
sides of the architecture boundary).  The state/risk half of this file is
therefore stated on the Euclidean input space `E d`, where
`dist (r • s) s = |r − 1| * ‖s‖` (`dist_smul_sub`) is the transported form of
the lattice identity above.

## What is *not* here

* The privacy half (`CountChannelRelease.lean`).
* The state limit itself; its `Tendsto` is consumed from
  `Setup/DPProfileMixtureShifted.lean`.
* The uniform-over-`H` state limit (`Setup/DPCountStateLimit.lean`).
* The removal of the target remainder by differentiability of `ψ`, the slow
  index schedule, and the final `ξ ↓ 0` limit.
* The lower-bound side.

The “uniform in `H`” inputs are kept as *explicit named hypotheses*: the
`w_n → J` uniformity appears as `∀ᶠ n, ∀ h ∈ H`, and the output-law convergence
of the recalibrated release appears as a single `Tendsto` hypothesis, whose
suppliers are named in the docstrings.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} {n : ℕ}

/-! ## 1. Recalibration of the kernel input (`η_n / γ_n → 1`) -/

section Recalibration

variable [Fintype X] [DecidableEq X]

/-- **The count input is a scalar multiple of the unit-spacing input.**
`H_n = η (C_n − n π₀) = η • (C_n − n π₀)`.  This is the algebraic form of
“`H_n` differs from `γ_n (C_n − n π₀)` by the scalar `η_n/γ_n`”. -/
theorem countChannelQuery_eq_smul_one (η : ℝ) (π : X → ℝ) (S : Dataset X n) :
    countChannelQuery η π S = η • countChannelQuery 1 π S := by
  funext a
  show η * ((datasetCounts S a : ℝ) - (n : ℝ) * π a) =
    η * (1 * ((datasetCounts S a : ℝ) - (n : ℝ) * π a))
  ring

/-- **The two calibrations differ by the scalar `η/γ`.**  For `γ ≠ 0`,
`H_n = (η/γ) • (γ (C_n − n π₀))`. -/
theorem countChannelQuery_eq_ratio_smul (η γ : ℝ) (π : X → ℝ) (hγ : γ ≠ 0)
    (S : Dataset X n) :
    countChannelQuery η π S = (η / γ) • countChannelQuery γ π S := by
  funext a
  show η * ((datasetCounts S a : ℝ) - (n : ℝ) * π a) =
    (η / γ) * (γ * ((datasetCounts S a : ℝ) - (n : ℝ) * π a))
  field_simp

/-- **The `E_k` distance between the two calibrated inputs is the recalibration
scalar times the unit-spacing norm.**  With `η = r γ` the right-hand side is
`|r − 1| · |γ| · ‖C_n − n π₀‖_{E_k}`. -/
theorem dist_countChannelQuery_scaled (η γ : ℝ) (π : X → ℝ) (S : Dataset X n) :
    dist (countChannelQuery η π S) (countChannelQuery γ π S) =
      |η - γ| * ‖countChannelQuery 1 π S‖ := by
  have h : ∀ a : X, (countChannelQuery η π S) a - (countChannelQuery γ π S) a =
      (η - γ) * (countChannelQuery 1 π S) a := by
    intro a
    simp only [countChannelQuery_apply, one_mul]
    ring
  rw [CountChannelVector.dist_eq_halfL1, CountChannelVector.norm_eq_halfL1Norm]
  simp only [halfL1, CountChannelVector.halfL1Norm, h, abs_mul]
  rw [← Finset.mul_sum]
  ring

/-- The manuscript's stated form of the preceding identity:
`dist = |η_n/γ_n − 1| · |γ_n| · ½‖a − nπ₀‖₁`, written with the ratio made
explicit. -/
theorem dist_countChannelQuery_ratio (η γ : ℝ) (π : X → ℝ) (hγ : γ ≠ 0)
    (S : Dataset X n) :
    dist (countChannelQuery η π S) (countChannelQuery γ π S) =
      |η / γ - 1| * |γ| * ‖countChannelQuery 1 π S‖ := by
  rw [dist_countChannelQuery_scaled]
  have h : (η / γ - 1) * γ = η - γ := by
    rw [sub_mul, div_mul_cancel₀ η hγ, one_mul]
  rw [← h, abs_mul]

/-- **The same identity on the count lattice `Λ_n`.**  The two scaled lattice
points of one and the same count profile differ by
`|η_n − γ_n| · ½‖a − nπ₀‖₁`, which is the manuscript's
`|η_n/γ_n − 1| · γ_n · ½‖a − nπ₀‖₁` for `γ_n > 0`. -/
theorem dist_countChannelLatticePoint_scaled (η γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hπ1 : ∑ a, π₀ a = 1) {n : ℕ} (c : DatasetCountProfile X n) :
    dist (countChannelLatticePoint η π₀ hπ1 c) (countChannelLatticePoint γ π₀ hπ1 c) =
      |η n - γ n| * halfL1 (centeredCountVector 1 π₀ c) 0 := by
  have hpoint : ∀ a : X,
      centeredCountVector (η n) π₀ c a - centeredCountVector (γ n) π₀ c a =
        (η n - γ n) * centeredCountVector 1 π₀ c a := by
    intro a
    simp only [centeredCountVector, one_mul]
    ring
  rw [CountChannelCentered.dist_eq_halfL1]
  simp only [countChannelLatticePoint_val, halfL1, hpoint, abs_mul, Pi.zero_apply,
    sub_zero]
  rw [← Finset.mul_sum]
  ring

/-! ### The modulus squeezes the recalibration

`Ω(d) = 1 ∧ (e^{2d} − 1 + d e^{2d})` (`countChannelModulus`) vanishes at `0`,
so a recalibration error `|η_n/γ_n − 1| · m_n` with `m_n` bounded is squeezed to
zero even though `m_n` itself need not vanish.  This is the formal content of
“the profile TV modulus … transfer[s] the risk”. -/

/-- `countChannelModulus` is continuous at `0` with value `0`. -/
theorem countChannelModulus_tendsto_zero {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => countChannelModulus (c n)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => 2 * c n) atTop (𝓝 (2 * 0)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul hc
  have he : Tendsto (fun n => Real.exp (2 * c n)) atTop (𝓝 (Real.exp (2 * 0))) :=
    (Real.continuous_exp.tendsto (2 * 0)).comp h2
  have h1 : Tendsto (fun n => Real.exp (2 * c n) - 1) atTop
      (𝓝 (Real.exp (2 * 0) - 1)) :=
    he.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have h3 : Tendsto (fun n => c n * Real.exp (2 * c n)) atTop
      (𝓝 (0 * Real.exp (2 * 0))) := hc.mul he
  have hsum : Tendsto
      (fun n => Real.exp (2 * c n) - 1 + c n * Real.exp (2 * c n)) atTop
      (𝓝 (Real.exp (2 * 0) - 1 + 0 * Real.exp (2 * 0))) := h1.add h3
  have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hsum
  simpa [countChannelModulus] using hmin

/-- **Recalibration squeeze.**  If `r_n → 1` and the kernel-input scale `m_n` is
nonnegative and bounded, then the channel modulus of the recalibration error
`(r_n − 1) m_n` tends to zero.  This is the step that lets the release at input
`H_n = η_n (C_n − nπ₀)` be compared with the state `γ_n (C_n − nπ₀)`: the state
can be restricted to a fixed bounded set for this deterministic comparison.
Tightness alone does not make random state norms uniformly bounded. The actual
calibrated-law limit is supplied by the arbitrary-scale count CLT and its
uniform risk corollary in `CountChannelReleaseRiskUniform`. -/
theorem countChannelModulus_mul_sub_one_tendsto_zero {r m : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hm : ∀ n, 0 ≤ m n) {M : ℝ} (hmM : ∀ n, m n ≤ M) :
    Tendsto (fun n => countChannelModulus ((r n - 1) * m n)) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (hm 0).trans (hmM 0)
  have habs : Tendsto (fun n => |r n - 1| * M) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => r n - 1) atTop (𝓝 (1 - 1)) :=
      hr.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h := hsub.abs.mul (tendsto_const_nhds (x := M))
    simpa using h
  apply countChannelModulus_tendsto_zero
  rw [Metric.tendsto_nhds] at habs ⊢
  intro ε hε
  filter_upwards [habs ε hε] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have h1 : |(r n - 1) * m n| ≤ |(|r n - 1| * M)| := by
    rw [abs_mul, abs_of_nonneg (hm n), abs_of_nonneg (mul_nonneg (abs_nonneg _) hM0)]
    exact mul_le_mul_of_nonneg_left (hmM n) (abs_nonneg _)
  linarith

/-- **`η_n / γ_n → 1`.**  The deterministic calibration
`η_n = dpCalibratedEta κ (ε_n) (δ_n)` of `main-lem:ambient-finite-calibration`
normalized by the privacy coordinate `γ_n = e^{ε_n} − 1 + δ_n`.  This consumes
`dpCalibrationRatio_tendsto_one_of_gamma` (`Setup/DPScales.lean`) together with
the nonnegative-budget identity
`dpCalibratedEta = dpCalibrationRatio * dpGamma`. -/
theorem dpCalibratedEta_div_dpGamma_tendsto_one (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n)) :
    Tendsto (fun n => dpCalibratedEta κ (ε n) (δ n) / dpGamma (ε n) (δ n))
      atTop (𝓝 1) := by
  refine (dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ).congr' ?_
  filter_upwards [hγ] with n hn
  rw [dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 (hε n) (hδ n)]
  field_simp

/-- **Kernel-input continuity along the recalibration.**  For a fixed legal
profile kernel and a bounded continuous test `F`, the map
`x ↦ ∫ F d K_x` is Lipschitz (`ProfileKernel.boundedLipschitzLift_lipschitzWith`),
so replacing the state `s_n → s` by the recalibrated state `r_n • s_n → s` does
not change the test integral.  This is the modulus-level statement that
“using `η_n` or `γ_n` makes no difference”. -/
theorem ProfileKernel.integral_test_tendsto_of_tendsto_smul {d : ℕ} {κ : ℝ}
    {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (F : Z →ᵇ ℝ)
    {s : ℕ → E d} {s_lim : E d} {r : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 s_lim)) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ z, F z ∂K.kernel (r n • s n)) atTop
      (𝓝 (∫ z, F z ∂K.kernel s_lim)) := by
  have hcont : Continuous (fun x : E d => ∫ z, F z ∂K.kernel x) := by
    have hcoe : (fun x : E d => ∫ z, F z ∂K.kernel x) =
        ⇑(K.boundedLipschitzLift hκ hκ1 F) := by
      funext x
      exact (ProfileKernel.boundedLipschitzLift_apply K hκ hκ1 F x).symm
    rw [hcoe]
    exact (K.boundedLipschitzLift_lipschitzWith hκ hκ1 F).continuous
  have hlim : Tendsto (fun n => r n • s n) atTop (𝓝 s_lim) := by
    simpa using hr.smul hs
  exact (hcont.tendsto s_lim).comp hlim

end Recalibration

/-! ## 2. Consumption of the mixture identification

The state limit with shift is taken verbatim from
`Setup/DPProfileMixtureShifted.lean`. -/

section MixtureConsumption

variable {d : ℕ} {κ : ℝ} {Z : Type*}
variable [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]

/-- **Weak output limit of the release at a converging input law.**  The fixed
kernel transports weak convergence of the input laws; this is the interface
through which the mixture identification below is consumed. -/
theorem countChannelRelease_outputLaw_tendsto_of_state
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hP : Tendsto P atTop (𝓝 P_lim)) :
    Tendsto (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)) :=
  profileKernelOutputProbabilityMeasure_tendsto K hκ hκ1 P P_lim hP

/-- **`eq:gaussian-kernel-output-mixture`, bounded continuous test form.**

Consumes the paper-shape weld
`profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_lambda`
(`Setup/DPProfileMixtureShifted.lean`) as input and extracts the test-function
convergence.  The limit is
`∫_{E_k} K_x N_k(√(1+λ)Bh, λΣ_{π₀})(dx)`, i.e. the release output law of the
Gaussian mixture `translatedCategoricalGaussianLaw (√λ • A) (√(1+λ) • B h)`;
the direction `h` stays free. -/
theorem gaussianKernelOutputMixture_integral_tendsto
    {p : ℕ} (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (Bop : E p →L[ℝ] E d) (h : E p)
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d)
    (hβ : Tendsto β atTop (𝓝 (Real.sqrt (1 + lam) • (Bop h))))
    (F : Z →ᵇ ℝ) :
    Tendsto
      (fun n => ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n) : Measure Z)) atTop
      (𝓝 (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
          (Real.sqrt (1 + lam) • (Bop h))) : Measure Z))) := by
  have hout := profileKernelOutputProbabilityMeasure_scaledShifted_tendsto_of_lambda
    q q₀ hq K hκ hκ1 A hA Bop h γ hγc lam hlam hγ β hβ
  exact MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hout F

/-- **The same mixture identification in `profileRisk` form**, for a nonnegative
bounded continuous loss.  This is the shape the risk closure downstream uses. -/
theorem gaussianKernelOutputMixture_profileRisk_tendsto
    {p : ℕ} (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (K : ProfileKernel κ (E d) Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (Bop : E p →L[ℝ] E d) (h : E p)
    (γ : ℕ → ℝ) (hγc : Tendsto γ atTop (𝓝 0))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (β : ℕ → E d)
    (hβ : Tendsto β atTop (𝓝 (Real.sqrt (1 + lam) • (Bop h))))
    (F : Z →ᵇ ℝ) (hF : ∀ z, 0 ≤ F z) :
    Tendsto
      (fun n => (profileRisk K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n)
        (fun z => ENNReal.ofReal (F z))).toReal) atTop
      (𝓝 ((profileRisk K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
          (Real.sqrt (1 + lam) • (Bop h)))
        (fun z => ENNReal.ofReal (F z))).toReal)) := by
  have hleft : (fun n => (profileRisk K
      (normalizedCategoricalCountLawVaryingScaledShifted q γ β n)
      (fun z => ENNReal.ofReal (F z))).toReal) =
      fun n => ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (normalizedCategoricalCountLawVaryingScaledShifted q γ β n) : Measure Z) := by
    funext n
    rw [profileKernelOutputProbabilityMeasure_coe]
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K _ F hF
  have hright : (profileRisk K
      (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
        (Real.sqrt (1 + lam) • (Bop h)))
      (fun z => ENNReal.ofReal (F z))).toReal =
      ∫ z, F z ∂(profileKernelOutputProbabilityMeasure K
        (translatedCategoricalGaussianLaw (Real.sqrt lam • A)
          (Real.sqrt (1 + lam) • (Bop h))) : Measure Z) := by
    rw [profileKernelOutputProbabilityMeasure_coe]
    exact profileRisk_toReal_eq_integral_of_boundedContinuous_nonneg K _ F hF
  rw [hleft, hright]
  exact gaussianKernelOutputMixture_integral_tendsto q q₀ hq K hκ hκ1 A hA Bop h
    γ hγc lam hlam hγ β hβ F

end MixtureConsumption

/-! ## 3. Projection and bounded convergence -/

section Projection

variable {p : ℕ}

/-- For a positive radius the radial clip factor is the continuous expression
`ρ / max t ρ`; this is what makes `Π_H` a continuous readout test. -/
theorem radialClipFactor_eq_div_max {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    radialClipFactor ρ t = ρ / max t ρ := by
  unfold radialClipFactor
  by_cases h : t ≤ ρ
  · rw [ite_eq_left h, max_eq_right h]
    exact (div_self hρ.ne').symm
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

/-- The radial clip factor is continuous at positive radius. -/
theorem continuous_radialClipFactor {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (radialClipFactor ρ) := by
  have h : radialClipFactor ρ = fun t : ℝ => ρ / max t ρ := by
    funext t
    exact radialClipFactor_eq_div_max hρ t
  rw [h]
  exact continuous_const.div (continuous_id.max continuous_const)
    (fun t => (lt_of_lt_of_le hρ (le_max_right t ρ)).ne')

/-- **`Π_H` is a continuous readout.**  The manuscript's metric projection onto
the closed `W`-ball is realized by `weightedRadialClip W θ₀ ρ`; at positive
radius its output depends continuously on `Z_n`. -/
theorem continuous_weightedRadialClip {d : ℕ} (W : E d →L[ℝ] E d) (θ₀ : E d)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (weightedRadialClip W θ₀ ρ) := by
  have h1 : Continuous
      (fun z : E d => radialClipFactor ρ (weightedNorm W (z - θ₀))) :=
    (continuous_radialClipFactor hρ).comp
      ((weightedNorm_continuous W).comp (continuous_id.sub continuous_const))
  have h2 : Continuous (fun z : E d => z - θ₀) := continuous_id.sub continuous_const
  have hgoal : (fun z : E d =>
      θ₀ + radialClipFactor ρ (weightedNorm W (z - θ₀)) • (z - θ₀)) =
      weightedRadialClip W θ₀ ρ := rfl
  rw [← hgoal]
  exact continuous_const.add (h1.smul h2)

/-- **`Π_H` does not increase loss at the normalized true targets.**  This is the
first half of `eq:fixed-kernel-projection-bound`: whenever the target `θ` lies in
the closed `W`-ball, the clipped loss at `θ` is dominated by the unclipped one.
-/
theorem countChannelProjection_no_loss_increase {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (θ₀ : E d) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E d)
    (hθ : weightedNorm W (θ - θ₀) ≤ ρ) (z : E d) :
    quadraticLoss W θ (weightedRadialClip W θ₀ ρ z) ≤ quadraticLoss W θ z :=
  quadraticLoss_weightedRadialClip_le W hW θ₀ ρ hρ θ hθ z

/-- **`Π_H` makes the loss uniformly bounded.**  This is the second half of
`eq:fixed-kernel-projection-bound`: on the ball, the clipped loss is at most
`4ρ²`, independently of `n`, of `Z_n` and of the target. -/
theorem countChannelProjection_loss_uniform_bound {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (θ₀ : E d) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E d)
    (hθ : weightedNorm W (θ - θ₀) ≤ ρ) (z : E d) :
    quadraticLoss W θ (weightedRadialClip W θ₀ ρ z) ≤ ENNReal.ofReal (4 * ρ ^ 2) :=
  quadraticLoss_weightedRadialClip_bound W hW θ₀ ρ hρ θ hθ z

/-- The weighted norm is `1`-Lipschitz under negation, hence the two-sided
triangle form used to move between the target `w_n(h)` and the limit `J h`. -/
theorem abs_weightedNorm_sub_le {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (x y : E d) :
    |weightedNorm W x - weightedNorm W y| ≤ weightedNorm W (x - y) := by
  rw [abs_le]
  constructor
  · have h := weightedNorm_add_le W hW (y - x) x
    rw [show (y - x) + x = y by abel,
      show y - x = -(x - y) by abel, weightedNorm_neg W hW (x - y)] at h
    linarith
  · have h := weightedNorm_add_le W hW (x - y) y
    rw [show x - y + y = x by abel] at h
    linarith

/-- The weighted quadratic form is controlled by an additive perturbation of its
argument: for `u, e`,
`|‖u + e‖²_W − ‖u‖²_W| ≤ ‖e‖_W (2‖u‖_W + ‖e‖_W)`. -/
theorem abs_weightedNorm_sq_sub_le {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (x e : E d) :
    |weightedNorm W (x + e) ^ 2 - weightedNorm W x ^ 2| ≤
      weightedNorm W e * (2 * weightedNorm W x + weightedNorm W e) := by
  have hA : weightedNorm W (x + e) ≤ weightedNorm W x + weightedNorm W e :=
    weightedNorm_add_le W hW x e
  have hB : |weightedNorm W (x + e) - weightedNorm W x| ≤ weightedNorm W e := by
    rw [abs_le]
    constructor
    · have h := weightedNorm_sub_le W hW (x + e) e
      rw [show x + e - e = x by abel] at h
      linarith
    · have h := weightedNorm_add_le W hW x e
      linarith
  have hfac : |weightedNorm W (x + e) ^ 2 - weightedNorm W x ^ 2| =
      |weightedNorm W (x + e) - weightedNorm W x| *
        (weightedNorm W (x + e) + weightedNorm W x) := by
    rw [sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (weightedNorm_nonneg W (x + e)) (weightedNorm_nonneg W x))]
    ring
  rw [hfac]
  exact mul_le_mul hB (by linarith)
    (add_nonneg (weightedNorm_nonneg W (x + e)) (weightedNorm_nonneg W x))
    (weightedNorm_nonneg W e)

/-- **Uniform control of the projected loss along a converging target.**  On the
closed `W`-ball of radius `ρ`, the squared `W`-distance from the (clipped)
output to `θ` and to `J` differ by at most
`‖θ − J‖_W (4ρ + ‖θ − J‖_W)`. -/
theorem abs_projectedInner_sub_le {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (θ₀ : E d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ J : E d) (z : E d) (hθ : weightedNorm W (θ - θ₀) ≤ ρ)
    (hJ : weightedNorm W (J - θ₀) ≤ ρ) :
    |⟪weightedRadialClip W θ₀ ρ z - θ, W (weightedRadialClip W θ₀ ρ z - θ)⟫ -
        ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫| ≤
      weightedNorm W (θ - J) * (4 * ρ + weightedNorm W (θ - J)) := by
  set c := weightedRadialClip W θ₀ ρ z with hc
  have hcr : weightedNorm W (c - θ₀) ≤ ρ := weightedRadialClip_radius W hW θ₀ ρ hρ z
  have hcJ : weightedNorm W (c - J) ≤ 2 * ρ := by
    calc weightedNorm W (c - J) = weightedNorm W ((c - θ₀) + (θ₀ - J)) := by
          rw [show c - J = (c - θ₀) + (θ₀ - J) by abel]
      _ ≤ weightedNorm W (c - θ₀) + weightedNorm W (θ₀ - J) := weightedNorm_add_le W hW _ _
      _ ≤ ρ + ρ := by
          refine add_le_add hcr ?_
          rw [show θ₀ - J = -(J - θ₀) by abel, weightedNorm_neg W hW]
          exact hJ
      _ = 2 * ρ := by ring
  have heq : weightedNorm W (J - θ) = weightedNorm W (θ - J) := by
    rw [show J - θ = -(θ - J) by abel, weightedNorm_neg W hW]
  have hmain := abs_weightedNorm_sq_sub_le W hW (c - J) (J - θ)
  have hdecomp : (c - J) + (J - θ) = c - θ := by abel
  rw [hdecomp] at hmain
  have hleft : ⟪c - θ, W (c - θ)⟫ = weightedNorm W (c - θ) ^ 2 :=
    (weightedNorm_sq W hW (c - θ)).symm
  have hright : ⟪c - J, W (c - J)⟫ = weightedNorm W (c - J) ^ 2 :=
    (weightedNorm_sq W hW (c - J)).symm
  rw [hleft, hright]
  refine hmain.trans ?_
  calc weightedNorm W (J - θ) * (2 * weightedNorm W (c - J) + weightedNorm W (J - θ))
      = weightedNorm W (θ - J) * (2 * weightedNorm W (c - J) + weightedNorm W (θ - J)) := by
        rw [heq]
    _ ≤ weightedNorm W (θ - J) * (2 * (2 * ρ) + weightedNorm W (θ - J)) :=
        mul_le_mul_of_nonneg_left (by linarith) (weightedNorm_nonneg W (θ - J))
    _ = weightedNorm W (θ - J) * (4 * ρ + weightedNorm W (θ - J)) := by ring

/-- **“A closed `W`-ball containing `{Jh}` in its interior also contains
`{w_n(h)}` for all sufficiently large `n`.”**

The interior condition is a uniform margin `η > 0`; the convergence of the
normalized targets is the explicit hypothesis `∀ᶠ n, ∀ h ∈ H, ‖w_n(h) − J h‖_W ≤ η`.
This is the manuscript's statement, with the uniformity over `H` (not just over
`h`) isolated as a named hypothesis — the supplier is the uniform state limit of
`Setup/DPCountStateLimit.lean`. -/
theorem eventually_weightedNorm_le_of_uniform_margin {d : ℕ}
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (θ₀ : E d)
    (J : E p → E d) (wn : ℕ → E p → E d) (Hset : Set (E p)) {ρ η : ℝ}
    (hJ : ∀ h ∈ Hset, weightedNorm W (J h - θ₀) ≤ ρ - η)
    (hw : ∀ᶠ n in atTop, ∀ h ∈ Hset, weightedNorm W (wn n h - J h) ≤ η) :
    ∀ᶠ n in atTop, ∀ h ∈ Hset, weightedNorm W (wn n h - θ₀) ≤ ρ := by
  filter_upwards [hw] with n hn h hh
  calc weightedNorm W (wn n h - θ₀)
      = weightedNorm W ((wn n h - J h) + (J h - θ₀)) := by
        rw [show wn n h - θ₀ = (wn n h - J h) + (J h - θ₀) by abel]
    _ ≤ weightedNorm W (wn n h - J h) + weightedNorm W (J h - θ₀) :=
        weightedNorm_add_le W hW _ _
    _ ≤ η + (ρ - η) := add_le_add (hn h hh) (hJ h hh)
    _ = ρ := by ring

/-- **Main theorem: the projected release transfers to the Gaussian mixture.**

Consumes the output-law weak convergence of the release (supplied by block 2
composed with the block-1 recalibration and the state limit
`eq:multinomial-state-limit`), a converging target sequence `w_n(h) → J h`, and
the ball-membership of both targets.  It then concludes the manuscript's
limited-supremum statement at the risk level: for every `ε > 0`, eventually

`E ‖Π_H(Z_n) − w_n(h)‖²_W ≤ E ‖Π_H(Z) − J h‖²_W + ε`,

where `Z ∼ K_{√(1+λ)Bh + √λG_{π₀}}`.

The proof is the bookkeeping of “projection does not increase loss and makes it
bounded”: the projected loss is bounded by `4ρ²` uniformly (hence a genuine
bounded test), the clip is continuous at positive radius (hence the limiting
loss is a bounded *continuous* test for weak convergence), and the target
convergence makes the two losses eventually uniformly close. -/
theorem countChannelRelease_projectedRisk_le_of_outputWeak {d : ℕ} {κ : ℝ}
    {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]
    (K : ProfileKernel κ (E d) (E p)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ₀ : E p) {ρ : ℝ}
    (hρ : 0 < ρ)
    (P : ℕ → ProbabilityMeasure (E d)) (P_lim : ProbabilityMeasure (E d))
    (hOutput : Tendsto (fun n => profileKernelOutputProbabilityMeasure K (P n)) atTop
      (𝓝 (profileKernelOutputProbabilityMeasure K P_lim)))
    (w : ℕ → E p) (J : E p) (hw : Tendsto w atTop (𝓝 J))
    (hInBall : ∀ᶠ n in atTop, weightedNorm W (w n - θ₀) ≤ ρ)
    (hInBallLim : weightedNorm W (J - θ₀) ≤ ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      profileRisk K (P n)
          (fun z => quadraticLoss W (w n) (weightedRadialClip W θ₀ ρ z)) ≤
        profileRisk K P_lim
            (fun z => quadraticLoss W J (weightedRadialClip W θ₀ ρ z)) +
          ENNReal.ofReal ε := by
  intro ε hε
  -- The limiting projected loss, in real form: a nonnegative bounded continuous test.
  set L : E p → ℝ :=
    fun z => ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ with hL
  have hLquad : ∀ z, quadraticLoss W J (weightedRadialClip W θ₀ ρ z) =
      ENNReal.ofReal (L z) := by
    intro z
    rw [hL]
    rfl
  have hLcont : Continuous L := by
    have hf : Continuous
        (fun z : E p => weightedNorm W (weightedRadialClip W θ₀ ρ z - J)) :=
      (weightedNorm_continuous W).comp
        ((continuous_weightedRadialClip W θ₀ hρ).sub continuous_const)
    have h : L = fun z : E p =>
        weightedNorm W (weightedRadialClip W θ₀ ρ z - J) *
          weightedNorm W (weightedRadialClip W θ₀ ρ z - J) := by
      funext z
      show ⟪weightedRadialClip W θ₀ ρ z - J, W (weightedRadialClip W θ₀ ρ z - J)⟫ =
        weightedNorm W (weightedRadialClip W θ₀ ρ z - J) *
          weightedNorm W (weightedRadialClip W θ₀ ρ z - J)
      rw [← weightedNorm_sq W hW (weightedRadialClip W θ₀ ρ z - J), pow_two]
    rw [h]
    exact hf.mul hf
  have hLnonneg : ∀ z, 0 ≤ L z := by
    intro z
    rw [hL]
    exact hW.2 _
  have hLle : ∀ z, L z ≤ 4 * ρ ^ 2 := by
    intro z
    have hb := quadraticLoss_weightedRadialClip_bound W hW θ₀ ρ hρ.le J hInBallLim z
    have h1 : L z = (quadraticLoss W J (weightedRadialClip W θ₀ ρ z)).toReal := by
      rw [hLquad z, ENNReal.toReal_ofReal (hLnonneg z)]
    rw [h1]
    calc (quadraticLoss W J (weightedRadialClip W θ₀ ρ z)).toReal
        ≤ (ENNReal.ofReal (4 * ρ ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      _ = 4 * ρ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  -- The bounded continuous test `L`.
  let Fbc : E p →ᵇ ℝ := BoundedContinuousFunction.mk (ContinuousMap.mk L hLcont)
    ⟨4 * ρ ^ 2, by
      intro x y
      rw [Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hLnonneg x, hLle x, hLnonneg y, hLle y]⟩
  have hFbc : ⇑Fbc = L := rfl
  -- Bounded convergence: the fixed limiting test converges along the release laws.
  have hIntTend : Tendsto (fun n => ∫ z, L z ∂(profileKernelOutputProbabilityMeasure
      K (P n) : Measure (E p))) atTop
      (𝓝 (∫ z, L z ∂(profileKernelOutputProbabilityMeasure K P_lim :
        Measure (E p)))) := by
    have h := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      hOutput Fbc
    simpa only [hFbc] using h
  -- The recalibration tolerance.  The slack is split in half: one half pays for
  -- the pointwise gap `loss_n ≤ L + ·`, the other for the limiting integral
  -- `∫ L ∂P_n ≤ ∫ L ∂P_lim + ·`.
  have hε2 : 0 < ε / 2 := by linarith
  set η' : ℝ := min 1 ((ε / 2) / (4 * ρ + 1)) with hη'
  have hη'pos : 0 < η' := lt_min zero_lt_one (div_pos hε2 (by linarith))
  have hη'le1 : η' ≤ 1 := min_le_left _ _
  have hη'le : η' * (4 * ρ + 1) ≤ ε / 2 := by
    have h1 : η' ≤ (ε / 2) / (4 * ρ + 1) := min_le_right _ _
    have hpos : 0 < 4 * ρ + 1 := by linarith
    calc η' * (4 * ρ + 1) ≤ ((ε / 2) / (4 * ρ + 1)) * (4 * ρ + 1) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) (ne_of_gt hpos)
  have hwn : ∀ᶠ n in atTop, weightedNorm W (w n - J) ≤ η' := by
    have h0 : Tendsto (fun n => weightedNorm W (w n - J)) atTop (𝓝 0) := by
      have hwJ : Tendsto (fun n => w n - J) atTop (𝓝 (J - J)) :=
        hw.sub (tendsto_const_nhds (x := J))
      have h : Tendsto (fun n => weightedNorm W (w n - J)) atTop
          (𝓝 (weightedNorm W (J - J))) :=
        ((weightedNorm_continuous W).tendsto (J - J)).comp hwJ
      have hJJ : weightedNorm W (J - J) = 0 := by
        rw [show J - J = (0 : E p) by abel]
        simp [weightedNorm]
      rwa [hJJ] at h
    filter_upwards [(Metric.tendsto_nhds.mp h0) η' hη'pos] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg W _)] at hn
    exact hn.le
  -- Pointwise control of the varying projected loss by the limiting one.
  have hclose : ∀ᶠ n in atTop, ∀ z : E p,
      |⟪weightedRadialClip W θ₀ ρ z - w n, W (weightedRadialClip W θ₀ ρ z - w n)⟫ -
        L z| ≤ ε / 2 := by
    filter_upwards [hInBall, hwn] with n hnball hnw z
    have hb := abs_projectedInner_sub_le W hW θ₀ hρ.le (w n) J z hnball hInBallLim
    have hE0 : 0 ≤ weightedNorm W (w n - J) := weightedNorm_nonneg W _
    have hE1 : weightedNorm W (w n - J) ≤ 1 := hnw.trans hη'le1
    have hstep : weightedNorm W (w n - J) * (4 * ρ + weightedNorm W (w n - J)) ≤ ε / 2 := by
      calc weightedNorm W (w n - J) * (4 * ρ + weightedNorm W (w n - J))
          ≤ weightedNorm W (w n - J) * (4 * ρ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hE0
        _ ≤ η' * (4 * ρ + 1) := mul_le_mul_of_nonneg_right hnw (by linarith)
        _ ≤ ε / 2 := hη'le
    exact hb.trans hstep
  have hIntLe : ∀ᶠ n in atTop, ∫ z, L z ∂(profileKernelOutputProbabilityMeasure K (P n) :
      Measure (E p)) ≤ (∫ z, L z ∂(profileKernelOutputProbabilityMeasure K P_lim :
      Measure (E p))) + ε / 2 :=
    hIntTend.eventually (eventually_le_nhds (lt_add_of_pos_right _ hε2))
  have hLmeas : Measurable (fun z : E p => ENNReal.ofReal (L z)) :=
    (ENNReal.continuous_ofReal.comp hLcont).measurable
  filter_upwards [hclose, hIntLe] with n hcl hle
  calc profileRisk K (P n)
        (fun z => quadraticLoss W (w n) (weightedRadialClip W θ₀ ρ z))
      = ∫⁻ z, ENNReal.ofReal
          ⟪weightedRadialClip W θ₀ ρ z - w n, W (weightedRadialClip W θ₀ ρ z - w n)⟫
          ∂(profileKernelOutputProbabilityMeasure K (P n) : Measure (E p)) := by
        rw [profileRisk_eq_bind K (P n : Measure (E d))
          (fun z => quadraticLoss W (w n) (weightedRadialClip W θ₀ ρ z))
          ((measurable_quadraticLoss W (w n)).comp
            (weightedRadialClip_measurable W θ₀ ρ))]
        rfl
    _ ≤ ∫⁻ z, (ENNReal.ofReal (L z) + ENNReal.ofReal (ε / 2)) ∂
          (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p)) := by
        apply lintegral_mono
        intro z
        have hsub : ⟪weightedRadialClip W θ₀ ρ z - w n,
            W (weightedRadialClip W θ₀ ρ z - w n)⟫ ≤ L z + ε / 2 := by
          have h1 : ⟪weightedRadialClip W θ₀ ρ z - w n,
              W (weightedRadialClip W θ₀ ρ z - w n)⟫ - L z ≤
              |⟪weightedRadialClip W θ₀ ρ z - w n,
                W (weightedRadialClip W θ₀ ρ z - w n)⟫ - L z| := le_abs_self _
          linarith [hcl z]
        calc ENNReal.ofReal
              ⟪weightedRadialClip W θ₀ ρ z - w n,
                W (weightedRadialClip W θ₀ ρ z - w n)⟫
            ≤ ENNReal.ofReal (L z + ε / 2) := ENNReal.ofReal_le_ofReal hsub
          _ = ENNReal.ofReal (L z) + ENNReal.ofReal (ε / 2) :=
              ENNReal.ofReal_add (hLnonneg z) hε2.le
    _ = (∫⁻ z, ENNReal.ofReal (L z) ∂
          (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) +
          ENNReal.ofReal (ε / 2) := by
        rw [lintegral_add_left hLmeas, lintegral_const, measure_univ, mul_one]
    _ ≤ (∫⁻ z, ENNReal.ofReal (L z) ∂
          (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) +
          ENNReal.ofReal ε := by
        have hconv : (∫⁻ z, ENNReal.ofReal (L z) ∂
            (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) =
            ENNReal.ofReal (∫ z, L z ∂
              (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) :=
          (ofReal_integral_eq_lintegral_ofReal
            ⟨hLcont.aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hLnonneg z)]
                exact hLle z)⟩
            (Filter.Eventually.of_forall hLnonneg)).symm
        have hconvLim : (∫⁻ z, ENNReal.ofReal (L z) ∂
            (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) =
            ENNReal.ofReal (∫ z, L z ∂
              (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) :=
          (ofReal_integral_eq_lintegral_ofReal
            ⟨hLcont.aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hLnonneg z)]
                exact hLle z)⟩
            (Filter.Eventually.of_forall hLnonneg)).symm
        rw [hconv, hconvLim]
        have h1 : ENNReal.ofReal (∫ z, L z ∂
              (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) ≤
            ENNReal.ofReal (∫ z, L z ∂
              (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) +
              ENNReal.ofReal (ε / 2) :=
          (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
        have hεsplit : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) =
            ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le]
          ring_nf
        calc ENNReal.ofReal (∫ z, L z ∂
                (profileKernelOutputProbabilityMeasure K (P n) : Measure (E p))) +
              ENNReal.ofReal (ε / 2)
            ≤ (ENNReal.ofReal (∫ z, L z ∂
                  (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) +
                ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
              add_le_add h1 le_rfl
          _ = ENNReal.ofReal (∫ z, L z ∂
                  (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p))) +
                ENNReal.ofReal ε := by
              rw [add_assoc, hεsplit]
    _ = profileRisk K P_lim
          (fun z => quadraticLoss W J (weightedRadialClip W θ₀ ρ z)) +
          ENNReal.ofReal ε := by
        have hP : profileRisk K P_lim
            (fun z => quadraticLoss W J (weightedRadialClip W θ₀ ρ z)) =
            ∫⁻ z, ENNReal.ofReal (L z) ∂
              (profileKernelOutputProbabilityMeasure K P_lim : Measure (E p)) := by
          rw [profileRisk_eq_bind K (P_lim : Measure (E d))
            (fun z => quadraticLoss W J (weightedRadialClip W θ₀ ρ z))
            ((measurable_quadraticLoss W J).comp (weightedRadialClip_measurable W θ₀ ρ))]
          simp only [hLquad, profileKernelOutputProbabilityMeasure_coe]
        rw [hP]

end Projection

/-- Exact normalization of the manuscript's affine estimator readout. It
preserves extended risk, so no moment or finite-risk premise is needed. -/
theorem countChannelEstimatorPostprocess_normalizedRisk
    {X : Type*} [MeasurableSpace X] {n p : ℕ}
    (M : Mechanism X (E p) n) (P : Measure (Dataset X n))
    (proj : E p → E p) (hproj : Measurable proj)
    (ψ₀ θ : E p) (σ : ℝ) (hσ : σ ≠ 0) (W : E p →L[ℝ] E p) :
    ENNReal.ofReal ((σ⁻¹) ^ 2) *
      quadraticRisk (M.postprocess (countChannelEstimatorPostprocess proj ψ₀ σ)
        (measurable_countChannelEstimatorPostprocess proj hproj ψ₀ σ)) P W θ =
      mechanismRisk M P (fun z => quadraticLoss W (σ⁻¹ • (θ - ψ₀)) (proj z)) := by
  rw [quadraticRisk_postprocess]
  rw [← mechanismRisk_const_mul M P
    (fun z => quadraticLoss W θ (countChannelEstimatorPostprocess proj ψ₀ σ z))
    ((measurable_quadraticLoss W θ).comp
      (measurable_countChannelEstimatorPostprocess proj hproj ψ₀ σ))
    (ENNReal.ofReal ((σ⁻¹) ^ 2))]
  congr 1
  funext z
  have hi := centeredScaledReadout_quadraticLoss ψ₀ θ
    (countChannelEstimatorPostprocess proj ψ₀ σ z) σ⁻¹ W
  simpa only [centeredScaledReadout, countChannelEstimatorPostprocess,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hσ, one_smul] using hi.symm

end FormalDP
end
