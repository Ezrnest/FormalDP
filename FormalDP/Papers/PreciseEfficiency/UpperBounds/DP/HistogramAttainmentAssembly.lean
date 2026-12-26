import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramProfileTransfer
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRiskTransfer
import FormalDP.Papers.PreciseEfficiency.Setup.DPSlowDiagonal
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramAttainmentAssembly

The privacy-regime attainment estimate uses
*Profile error control* and *Slow diagonal and target reconstruction*.
These two arguments are
combined with the *Histogram-to-profile transfer* into

  `limsup_n sup_{h ∈ K₀} E ‖Π_R(Z_{n,mₙ}/rₙ) − J h‖²_W ≤ 𝔉_{J,W}(K)`,

i.e. the last display of the proof of `lem:ambient-kernel-implementation`
before the estimator `ψ̂_n = ψ(θ₀) + Ū_{n,mₙ,Rₙ}/τ_n` is formed.

## What is assembled here

The pieces were already in the library; this file only glues them.

* `profileRisk_ambient_projection_transfer_readoutRadius`
  (`UpperBounds/DP/HistogramRiskTransfer.lean`) is
  `eq:ambient-profile-risk-transfer` with the named `Λ_J = readoutRadius J W K₀`
  and `Π_R = weightedRadialClip W 0 (Λ_J R)`, giving, for every `n` and every
  `h ∈ K₀`,

    `E‖Ū − Jh‖²_W ≤ r_n^{-2} 𝔉 E e^{κD_h} + 4Λ_J²R_n² E Δ_κ(D_h)`.

* `mgf_histogramProfileDeviation_le`,
  `integral_dpProfileDelta_histogramProfileDeviation_le`,
  `integral_dpProfileDelta_one_histogramProfileDeviation_eq_zero` and
  `integral_dpProfileDelta_zero_histogramProfileDeviation_le`
  (`UpperBounds/DP/HistogramProfileTransfer.lean`) are the four
  *profile error control* displays `1`–`4`; they are consumed here through the
  real-integral hypotheses `hmgf` / `hΔ`, so that the file is not tied to the
  particular histogram functional that supplies them.

* `tendsto_sq_mul_exp_sub_one_of_tendsto_mul` (same file) is the squeezing
  `x → 0`, `R²x → 0 ⟹ R²(e^x − 1) → 0` of the slow diagonal.

* `tendsto_sq_mul_ambientZeroBranchDefect` (below) reduces the slow-diagonal
  conditions of `eq:ambient-slow-diagonal` — as produced by
  `Setup/DPSlowDiagonal.exists_slowRadius_index_diagonal` — to the vanishing
  rate the `κ = 0` branch needs; `tendsto_sq_mul_of_cube_mul` is the auxiliary
  step that upgrades the diagonal's *cubic* conditions on `a_m` and `ω` to
  quadratic ones.

## The three `κ` branches

The manuscript's *profile error control* splits into `0 < κ < 1`, `κ = 1` and
`κ = 0`, and the defect term is handled differently in each:

* `0 < κ < 1`: `E Δ_κ(D) = ((1−κ)/κ)(E e^{κD} − 1) ≤ ((1−κ)/κ)(e^{x} − 1)`,
  so the defect term is controlled by `R_n²(e^{x} − 1) → 0`;
* `κ = 1`: `Δ_1 ≡ 0`, so the defect term vanishes identically and no rate
  hypothesis on `R_n` is needed at all;
* `κ = 0`: `E Δ_0(D) = E D ≤ r_n b_n + (r_n γ_n/2)√(d_{m_n} n)`, so the defect
  term is controlled by `R_n² (r_n b_n + (r_nγ_n/2)√(d_{m_n} n)) → 0`, which the
  slow diagonal supplies through `R_n³ a_{m_n} → 0`, `R_n³ ω(C₀R_n/τ_n) → 0`
  and `R_n² √(d_{m_n} n γ_n²) → 0`.

All three are stated as separate theorems; none is an instance of another.

## The calibration `r_n`

The Lean name of the manuscript's `r_n = η_n/γ_n` is
`dpCalibrationRatio κ (ε n) (δ n)` (`Setup/DPScales.lean`), and
`dpCalibrationRatio_tendsto_one_of_gamma` is exactly `r_n → 1` from
`(e^{ε_n}−1)/γ_n → κ`.  The assembly therefore takes `Tendsto r atTop (𝓝 1)`
as a hypothesis; the manuscript's degeneracy convention at the finitely many
indices with `η_n = 0` (a fixed data-independent output) is *not* formalised
here, which is why `0 < r_n` is an explicit hypothesis alongside `r_n → 1`.

## The ambient space `E₀`: the tangent-`L¹` bridge

`UpperBounds/DP/HistogramBias.lean` models the manuscript's ambient space `E₀`
by the half-`L¹` functional `ambientNorm P₀ g = (∫ |g| ∂P₀)/2`, while the
library's concrete realization of `E₀` as a seminormed space is the centred
`L¹` tangent space `TangentL1 μ` of
`FormalDP/Statistics/DensityModels/TangentL1.lean`, whose `halfTangentCoordinate`
is the `1/2`-weighted `L¹` class of a zero-mean representative.  The two models
are identified **here**, not hypothesized: `halfTangentCoordinate_dist_eq_ambientNorm`
proves

  `dist (halfTangentCoordinate g …) (halfTangentCoordinate k …) = ambientNorm μ (g − k)`

from the library's `halfTangentCoordinate_dist` and `Real.norm_eq_abs`.  With
`halfTangentCoordinate_scoreDirection_smul` (for the target `A h = ⟪s, h⟫` of
the scaled window `r_n K₀`) and `halfTangentCoordinate_dist_const_mul` (for the
factor `r_n`), the abstract-`V` assembly above is instantiated in
`limsup_profileRisk_le_of_slowDiagonal_tangentL1` at `V := TangentL1 μ`, where
the deviation hypothesis is stated in the manuscript's own terms,

  `D_{n,m,h}(S) = r_n · ambientNorm μ (G_{n,h}(S) − ⟪s, h⟫)`,

and `dist` on an abstract `V` no longer occurs.  So the earlier gap (a) — the
identification of `E₀` with a half-`L¹` space — is closed.

Hypotheses for this instantiation include the following.

* `hGint` / `hGm`: `halfTangentCoordinate` is a function of an `Integrable`
  *representative of zero integral*, so the ambient fields `G_{n,h}(S)` must be
  supplied together with those two facts. The genuine `histogramInput` already
  has zero integral in the evaluation variable under P₀ for every dataset,
  by `integral_histogramInput_eq_zero`. Its expectation over the random dataset
  under Pθⁿ is `histogramMeanFunction`, which need not be zero. These are distinct
  integrations; the actual tangent input does not subtract its dataset mean.
* `hGmeas`: measurability of `ω ↦ halfTangentCoordinate (G … )`, i.e. that the
  parametrised family of `L¹` classes is a random variable.  This is *not*
  automatic from a.e. measurability of the representatives and is kept
  explicit; it is what `profileRisk` (a pushforward) needs.
* `hF` / `hΔ` (or `hmgf` in the `0 < κ < 1` corollary): the manuscript's
  *profile error control*, displays 1 and 2, in the half-`L¹` metric — the same
  content as the `hF`/`hΔ` of the abstract-`V` theorems, only transported by the
  bridge.

The window `sup` is taken over the local set `K₀` (rather than the scaled
`R_n K₀`) because in this library the window enters the transfer only through
`weightedNorm W (J h) ≤ readoutRadius J W K₀ * R_n`, which
`weightedNorm_le_readoutRadius_mul` supplies from `h ∈ K₀` and `R_n ≥ 1`.

## What is *not* here

The `η_n = 0` degeneracy convention of the manuscript — a fixed
data-independent output at those indices — is **not** formalised, which is why
`0 < r_n` is an explicit hypothesis alongside `r_n → 1` in every theorem below;
`r_n → 1` itself is available as `dpCalibrationRatio_tendsto_one_of_gamma`.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

/-! ## The real-to-`ℝ≥0∞` bridges for the profile factor and defect

The transfer inequality of `HistogramRiskTransfer` keeps `E e^{κD}` and
`E Δ_κ(D)` inside `lintegral`s of `profileFactor` and `profileDefect`.  The
profile error control of `HistogramProfileTransfer` produces them as *real*
integrals.  These three lemmas are the conversion, via
`ofReal_integral_eq_lintegral_ofReal`. -/

/-- **`E e^{κD} ≤ e^{x}` in `lintegral` form.** -/
theorem lintegral_profileFactor_le_ofReal_exp_of_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {κ x : ℝ}
    (hD : Integrable (fun ω => Real.exp (κ * D ω)) P)
    (hmgf : ∫ ω, Real.exp (κ * D ω) ∂P ≤ Real.exp x) :
    ∫⁻ ω, profileFactor κ (D ω) ∂P ≤ ENNReal.ofReal (Real.exp x) := by
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (κ * D ω) :=
    Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hEq : ∫⁻ ω, profileFactor κ (D ω) ∂P
      = ENNReal.ofReal (∫ ω, Real.exp (κ * D ω) ∂P) := by
    simp only [profileFactor]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hD hnn).symm
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal hmgf

/-- `D ↦ Δ_κ(D)` is integrable as soon as `D ↦ e^{κD}` is, for `κ > 0`:
`Δ_κ(d) = ((1−κ)/κ)(e^{κd} − 1)`. -/
theorem integrable_dpProfileDelta_of_integrable_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hD : Integrable (fun ω => Real.exp (κ * D ω)) P) :
    Integrable (fun ω => dpProfileDelta κ (D ω)) P := by
  refine ((hD.sub (integrable_const (1 : ℝ))).const_mul ((1 - κ) / κ)).congr ?_
  filter_upwards with ω
  rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ, div_mul_eq_mul_div,
    mul_div_assoc]
  simp only [Pi.sub_apply]

/-- **`E Δ_κ(D) ≤ c` in `lintegral` form** (the `0 < κ < 1` branch, and also the
`κ = 1` branch where `Δ_1 ≡ 0`). -/
theorem lintegral_profileDefect_le_ofReal_of_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {κ c : ℝ}
    (hDint : Integrable (fun ω => dpProfileDelta κ (D ω)) P)
    (hDnn : 0 ≤ᵐ[P] fun ω => dpProfileDelta κ (D ω))
    (hΔ : ∫ ω, dpProfileDelta κ (D ω) ∂P ≤ c) :
    ∫⁻ ω, profileDefect κ (D ω) ∂P ≤ ENNReal.ofReal c := by
  have hEq : ∫⁻ ω, profileDefect κ (D ω) ∂P
      = ENNReal.ofReal (∫ ω, dpProfileDelta κ (D ω) ∂P) := by
    simp only [profileDefect]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hDint hDnn).symm
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal hΔ

/-- **`E Δ_0(D) = E D ≤ c` in `lintegral` form** (the `κ = 0` branch), for a
nonnegative deviation. -/
theorem lintegral_profileDefect_zero_le_ofReal_of_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {c : ℝ}
    (hDint : Integrable D P) (hDnn : 0 ≤ᵐ[P] D)
    (hΔ : ∫ ω, D ω ∂P ≤ c) :
    ∫⁻ ω, profileDefect 0 (D ω) ∂P ≤ ENNReal.ofReal c := by
  have hpd : (fun ω => dpProfileDelta 0 (D ω)) =ᵐ[P] D :=
    hDnn.mono fun ω hω => dpProfileDelta_zero hω
  refine lintegral_profileDefect_le_ofReal_of_integral_le (hDint.congr hpd.symm) ?_ ?_
  · filter_upwards [hDnn, hpd] with ω h1 h2
    rw [h2]
    exact h1
  · rw [integral_congr_ae hpd]
    exact hΔ

/-! ## The two-term bound at the slow diagonal

`r_n^{-2} 𝔉 E e^{κD} + 4Λ²R_n² E Δ_κ(D) → 𝔉`.  The first summand needs
`r_n → 1` and `x_n → 0`; the second needs `R_n² c_n → 0` for the defect bound
`c_n`.  This is the *slow diagonal* display, before any information about the
shape of `c_n` is used. -/

/-- **The two-term risk bound collapses to `𝔉`.**

`ENNReal.ofReal r⁻² * 𝔉 * ofReal (e^{x}) + ofReal (4(ΛR)²) * ofReal c → 𝔉`
under `r → 1`, `x → 0` and `R² c → 0`.  Nothing else about `c` is used beyond
that rate, which is why the three `κ` branches only differ in how they produce
it. -/
theorem tendsto_twoTermRiskBound (𝔉 : ℝ≥0∞) (Λ : ℝ) (r R x c : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 1))
    (hx : Tendsto x atTop (𝓝 0))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    Tendsto (fun n =>
        ENNReal.ofReal ((r n)⁻¹ ^ 2) * 𝔉 * ENNReal.ofReal (Real.exp (x n)) +
        ENNReal.ofReal (4 * (Λ * R n) ^ 2) * ENNReal.ofReal (c n)) atTop (𝓝 𝔉) := by
  have hrinv : Tendsto (fun n => ENNReal.ofReal ((r n)⁻¹ ^ 2)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n => (r n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).pow 2
    simpa using ENNReal.tendsto_ofReal hbase
  have hexp : Tendsto (fun n => ENNReal.ofReal (Real.exp (x n))) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n => Real.exp (x n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hx
    simpa using ENNReal.tendsto_ofReal hbase
  have hfirst : Tendsto (fun n =>
      ENNReal.ofReal ((r n)⁻¹ ^ 2) * 𝔉 * ENNReal.ofReal (Real.exp (x n)))
      atTop (𝓝 𝔉) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ((r n)⁻¹ ^ 2) * 𝔉) atTop (𝓝 (1 * 𝔉)) :=
      ENNReal.Tendsto.mul hrinv (Or.inl one_ne_zero) tendsto_const_nhds
        (Or.inr ENNReal.one_ne_top)
    have h2 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.one_ne_top) hexp
      (Or.inl one_ne_zero)
    simpa using h2
  have hsecond : Tendsto (fun n =>
      ENNReal.ofReal (4 * (Λ * R n) ^ 2) * ENNReal.ofReal (c n)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n => 4 * Λ ^ 2 * (R n ^ 2 * c n)) atTop (𝓝 0) := by
      simpa using hRc.const_mul (4 * Λ ^ 2)
    have hof : Tendsto (fun n => ENNReal.ofReal (4 * Λ ^ 2 * (R n ^ 2 * c n)))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hreal
    refine hof.congr' ?_
    filter_upwards with n
    have hkey : 4 * Λ ^ 2 * (R n ^ 2 * c n) = 4 * (Λ * R n) ^ 2 * c n := by ring
    rw [hkey, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (Λ * R n) ^ 2)]
  have hsum := hfirst.add hsecond
  simpa using hsum

/-! ## Slow-diagonal bookkeeping

The two vanishing rates the assembly consumes, produced from the conditions of
`eq:ambient-slow-diagonal` (`Setup/DPSlowDiagonal.exists_slowRadius_index_diagonal`).

For the `0 < κ < 1` and `κ = 1` branches the rate is `R_n²(e^{x} − 1) → 0`, which
is `tendsto_sq_mul_exp_sub_one_of_tendsto_mul` from
`UpperBounds/DP/HistogramProfileTransfer.lean` applied to the two slower
conditions `x_n → 0` and `R_n² x_n → 0`.

For the `κ = 0` branch the rate is `R_n²(r_n b_n + (r_nγ_n/2)√(d_{m_n} n)) → 0`
with `b_n = (C₀R_n/2)(a_{m_n} + ω(C₀R_n/τ_n))`.  `eq:ambient-slow-diagonal`
gives `R_n³ a_{m_n} → 0` and `R_n³ ω(C₀R_n/τ_n) → 0`, which are *stronger* than
the required `R_n²` rates because `R_n → ∞`; the fluctuation term is literally
`R_n² √(d_{m_n} n γ_n²)` up to the factor `r_n/2`. -/

/-- `R_n³ f_n → 0` with `R_n → ∞` implies `R_n² f_n → 0`: divide by `R_n`.  This
is what upgrades the slow diagonal's *cubic* conditions on `a_m` and `ω` to the
quadratic rate the `κ = 0` defect needs. -/
theorem tendsto_sq_mul_of_cube_mul {R f : ℕ → ℝ}
    (hR : Tendsto R atTop atTop)
    (hf : Tendsto (fun n => R n ^ 3 * f n) atTop (𝓝 0)) :
    Tendsto (fun n => R n ^ 2 * f n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have h : Tendsto (fun n => (R n)⁻¹ * (R n ^ 3 * f n)) atTop (𝓝 0) := by
    simpa using hinv.mul hf
  refine h.congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  field_simp

/-- **The `κ = 0` defect rate from the slow diagonal.**

With the manuscript's calibrated bias `b_n = (C₀R_n/2)(a_{m_n} + ω(C₀R_n/τ_n))`,
the conditions `R_n³ a_{m_n} → 0`, `R_n³ ω(C₀R_n/τ_n) → 0` and
`R_n² √(d_{m_n} n γ_n²) → 0` give

  `R_n² (r_n b_n + (r_nγ_n/2)√(d_{m_n} n)) → 0`,

the rate required by the right side of `eq:ambient-zero-profile-error`
multiplied by `R_n²`. -/
theorem tendsto_sq_mul_ambientZeroBranchDefect
    {a : ℕ → ℝ} {ω : ℝ → ℝ} {d m : ℕ → ℕ} {τ γ r R : ℕ → ℝ} {C₀ : ℝ}
    (_hR : Tendsto R atTop atTop) (hr : Tendsto r atTop (𝓝 1))
    (hγnn : ∀ n, 0 ≤ γ n)
    (ha : Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0))
    (hω : Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
      atTop (𝓝 0)) :
    Tendsto (fun n => R n ^ 2 *
      (r n * ((C₀ * R n / 2) * (a (m n) + ω (C₀ * R n / τ n))) +
        (r n * γ n / 2) * Real.sqrt ((d (m n) : ℝ) * (n : ℝ)))) atTop (𝓝 0) := by
  have hA : Tendsto (fun n => (C₀ * r n / 2) * (R n ^ 3 * a (m n))) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => C₀ * r n / 2) atTop (𝓝 (C₀ * 1 / 2)) :=
      (hr.const_mul C₀).div_const 2
    simpa using hc.mul ha
  have hB : Tendsto (fun n => (C₀ * r n / 2) * (R n ^ 3 * ω (C₀ * R n / τ n)))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun n => C₀ * r n / 2) atTop (𝓝 (C₀ * 1 / 2)) :=
      (hr.const_mul C₀).div_const 2
    simpa using hc.mul hω
  have hC : Tendsto (fun n => (r n / 2) *
      (R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => r n / 2) atTop (𝓝 (1 / 2)) := hr.div_const 2
    simpa using hc.mul hd
  have hsum : Tendsto (fun n =>
      (C₀ * r n / 2) * (R n ^ 3 * a (m n)) +
        (C₀ * r n / 2) * (R n ^ 3 * ω (C₀ * R n / τ n)) +
        (r n / 2) * (R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2))))
      atTop (𝓝 0) := by
    simpa using (hA.add hB).add hC
  refine hsum.congr' ?_
  filter_upwards with n
  have hsq : Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)) =
      Real.sqrt ((d (m n) : ℝ) * (n : ℝ)) * γ n := by
    rw [show (d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)
        = ((d (m n) : ℝ) * (n : ℝ)) * γ n ^ 2 from by ring]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (d (m n) : ℝ) * (n : ℝ)),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (hγnn n)]
  rw [hsq]
  ring

/-! ## The tangent-`L¹` bridge: `dist` is `ambientNorm`

`UpperBounds/DP/HistogramBias.lean` models the manuscript's ambient space `E₀`
by the half-`L¹` functional `ambientNorm P₀ g = (∫ |g| ∂P₀)/2`.  The library's
concrete realization of `E₀` as a seminormed space is the centred `L¹` tangent
space `TangentL1 μ` (`FormalDP/Statistics/DensityModels/TangentL1.lean`), whose
`halfTangentCoordinate` is the `1/2`-weighted `L¹` class of a zero-mean
representative.  The first lemma below identifies the two models — the
`TangentL1`-distance of two half-coordinates *is* the `ambientNorm`-distance of
the representatives — so that the assembly can be instantiated at
`V := TangentL1 μ` without leaving that identification as a hypothesis.

The two lemmas after it are the bookkeeping for the scaling: the factor `r_n`
of the manifold `r_n K₀` (`halfTangentCoordinate_dist_const_mul`, which needs
`0 ≤ r_n` and is the reason `hrpos` appears in the instantiation) and the score
direction `A h = ⟪s, h⟫` (`halfTangentCoordinate_scoreDirection_smul`).
`ambientNorm_nonneg` is the pointwise nonnegativity of the half-`L¹` norm used
by the defect bounds. -/

/-- The half-`L¹` norm is nonnegative. -/
theorem ambientNorm_nonneg {X : Type*} [MeasurableSpace X] (P₀ : Measure X)
    (g : X → ℝ) : 0 ≤ ambientNorm P₀ g := by
  rw [ambientNorm]
  exact div_nonneg (integral_nonneg fun x => abs_nonneg _) (by norm_num)

/-- **The bridge: the `TangentL1` distance is the `ambientNorm` distance.**
Straight from `halfTangentCoordinate_dist` and `‖x‖ = |x|` on `ℝ`. -/
theorem halfTangentCoordinate_dist_eq_ambientNorm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (g k : X → ℝ) (hg : Integrable g μ) (hk : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0) :
    dist (halfTangentCoordinate g hg hgm) (halfTangentCoordinate k hk hkm)
      = ambientNorm μ (fun x => g x - k x) := by
  rw [halfTangentCoordinate_dist g k hg hk hgm hkm, ambientNorm]
  simp only [Real.norm_eq_abs]

/-- The half-coordinate commutes with scalar multiplication. -/
theorem halfTangentCoordinate_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : Integrable g μ) (hgm : ∫ x, g x ∂μ = 0) (c : ℝ) :
    halfTangentCoordinate (fun x => c * g x) (hg.const_mul c)
        (by rw [integral_const_mul, hgm, mul_zero])
      = c • halfTangentCoordinate g hg hgm := by
  refine Subtype.ext ?_
  simp only [halfTangentCoordinate, TangentL1.ofDerivative_coe, Submodule.coe_smul]
  have h := Integrable.toL1_smul (μ := μ) g hg c
  simp only [smul_eq_mul] at h
  rw [h, smul_comm]

/-- **The scaled bridge.**  Both half-coordinates scaled by `c ≥ 0`: the
distance scales by `c`, which is the factor `r_n` of the manuscript's
`D_{n,m,h} = r_n ‖H_{n,m} − A h‖_{E₀}`.  (`NormSMulClass` is not available on
the subtype, so this goes through `dist_eq_norm` and `norm_smul`.) -/
theorem halfTangentCoordinate_dist_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g k : X → ℝ) (hg : Integrable g μ) (hk : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0) {c : ℝ} (hc : 0 ≤ c) :
    dist (c • halfTangentCoordinate g hg hgm) (c • halfTangentCoordinate k hk hkm)
      = c * ambientNorm μ (fun x => g x - k x) := by
  rw [dist_eq_norm]
  erw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  congr 1
  exact (dist_eq_norm (halfTangentCoordinate g hg hgm)
    (halfTangentCoordinate k hk hkm)).symm.trans
      (halfTangentCoordinate_dist_eq_ambientNorm g k hg hk hgm hkm)

/-- The score direction is linear in the direction: this is the manifold
homogeneity `A (r_n • h) = r_n • A h` of the transfer inequality. -/
theorem ambientScoreDirection_smul {X : Type*} {p : ℕ} (s : X → E p) (h : E p) (c : ℝ) :
    ambientScoreDirection s (c • h) = fun x => c * ambientScoreDirection s h x := by
  funext x
  simp [ambientScoreDirection, real_inner_smul_right]

/-- **`A (c • h) = c • A h` for the concrete target `A h = halfTangentCoordinate ⟪s, h⟫`.**
This discharges the homogeneity hypothesis of the abstract assembly for the
manuscript's target map, so it is not left as a hypothesis of the
`TangentL1`-instantiated theorem. -/
theorem halfTangentCoordinate_scoreDirection_smul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} (s : X → E p) (h : E p) (c : ℝ)
    (hSint : Integrable (ambientScoreDirection s h) μ)
    (hSm : ∫ x, ambientScoreDirection s h x ∂μ = 0) :
    halfTangentCoordinate (ambientScoreDirection s (c • h))
        (by rw [ambientScoreDirection_smul]; exact hSint.const_mul c)
        (by rw [ambientScoreDirection_smul, integral_const_mul, hSm, mul_zero])
      = c • halfTangentCoordinate (ambientScoreDirection s h) hSint hSm := by
  simpa only [ambientScoreDirection_smul s h c] using
    halfTangentCoordinate_const_mul (ambientScoreDirection s h) hSint hSm c

/-! ## The `limsup` assembly

For each `n` the transfer inequality is applied to every `h ∈ K₀`, using the
profile error control bounds `hF` / `hΔ`; the resulting `sup` over `K₀` is then
dominated by the two-term bound of `tendsto_twoTermRiskBound`, and the `limsup`
of that bound is `𝔉`.  The order `sup_h` inside `limsup_n` is the manuscript's. -/

theorem limsup_profileRisk_le_of_slowDiagonal
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W := by
  have hstep : ∀ n, (⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
      quadraticLoss W (J h)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z))))
      ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) * ambientScoreSliceRisk K A J W *
          ENNReal.ofReal (Real.exp (x n)) +
        ENNReal.ofReal (4 * (readoutRadius J W K₀ * R n) ^ 2) * ENNReal.ofReal (c n) := by
    intro n
    refine iSup_le fun h => iSup_le fun hh => ?_
    refine (profileRisk_ambient_projection_transfer_readoutRadius K A J W hW
      (P n h) (H n h) (hH n h) hbdd hK₀ h hh (r n) (R n) (hrpos n) (hR n)
      hκ hκ1 (hA n h) (hJ n h)).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hF n h) bot_le)
      (mul_le_mul_of_nonneg_left (hΔ n h) bot_le)
  have hlim := tendsto_twoTermRiskBound (ambientScoreSliceRisk K A J W)
    (readoutRadius J W K₀) r R x c hr hx hRc
  have hls : limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
      quadraticLoss W (J h)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ limsup (fun n =>
          ENNReal.ofReal ((r n)⁻¹ ^ 2) * ambientScoreSliceRisk K A J W *
              ENNReal.ofReal (Real.exp (x n)) +
            ENNReal.ofReal (4 * (readoutRadius J W K₀ * R n) ^ 2) *
              ENNReal.ofReal (c n)) atTop :=
    limsup_le_limsup (Eventually.of_forall hstep) (by isBoundedDefault)
      (by isBoundedDefault)
  exact hls.trans (le_of_eq hlim.limsup_eq)

/-! ## The `0 < κ < 1` branch -/

/-- **`0 < κ < 1`.**  The defect term is
`((1−κ)/κ)(e^{x_{n,m,R}} − 1)`, so the assembly needs the real exponential
moment `E e^{κD} ≤ e^{x}` of *profile error control* display 1; display 2 is
then derived from it by `integral_dpProfileDelta_le_of_mgf_le`, and the
vanishing rate is `R_n²(e^{x} − 1) → 0`. -/
theorem limsup_profileRisk_le_of_kappa_pos_lt_one
    {κ : ℝ} (hκpos : 0 < κ) (hκ1 : κ < 1)
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (r R x : ℕ → ℝ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hDint : ∀ n h,
      Integrable (fun ω => Real.exp (κ * dist (H n h ω) (r n • A h))) (P n h))
    (hmgf : ∀ n h,
      ∫ ω, Real.exp (κ * dist (H n h ω) (r n • A h)) ∂(P n h) ≤ Real.exp (x n))
    (hRxn : Tendsto (fun n => R n ^ 2 * (Real.exp (x n) - 1)) atTop (𝓝 0)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W := by
  have hF : ∀ n h, ∫⁻ ω, profileFactor κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (Real.exp (x n)) := fun n h =>
    lintegral_profileFactor_le_ofReal_exp_of_integral_le (hDint n h) (hmgf n h)
  have hΔreal : ∀ n h,
      ∫ ω, dpProfileDelta κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
        (1 - κ) / κ * (Real.exp (x n) - 1) := fun n h =>
    integral_dpProfileDelta_le_of_mgf_le hκpos hκ1 (hDint n h) (hmgf n h)
  have hΔ : ∀ n h, ∫⁻ ω, profileDefect κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal ((1 - κ) / κ * (Real.exp (x n) - 1)) := fun n h =>
    lintegral_profileDefect_le_ofReal_of_integral_le
      (integrable_dpProfileDelta_of_integrable_exp hκpos (hDint n h))
      (Eventually.of_forall fun _ => dpProfileDelta_nonneg hκpos.le hκ1.le dist_nonneg)
      (hΔreal n h)
  have hRc : Tendsto (fun n => R n ^ 2 * ((1 - κ) / κ * (Real.exp (x n) - 1)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun n => ((1 - κ) / κ) * (R n ^ 2 * (Real.exp (x n) - 1)))
        atTop (𝓝 0) := by
      simpa using hRxn.const_mul ((1 - κ) / κ)
    refine h.congr' ?_
    filter_upwards with n
    ring
  exact limsup_profileRisk_le_of_slowDiagonal hκpos.le hκ1.le K A J W hW hbdd hK₀
    P H hH r R x (fun n => (1 - κ) / κ * (Real.exp (x n) - 1)) hrpos hr hR hA hJ hx
    hF hΔ hRc

/-! ## The `κ = 1` branch -/

/-- **`κ = 1`.**  `Δ_1 ≡ 0`, so the defect term of the transfer inequality is
identically zero and the assembly reduces to `r_n^{-2} 𝔉 E e^{D} → 𝔉`: no
vanishing rate for `R_n²(e^{x} − 1)` is required. -/
theorem limsup_profileRisk_le_of_kappa_eq_one
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel 1 V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (r R x : ℕ → ℝ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hDint : ∀ n h,
      Integrable (fun ω => Real.exp (1 * dist (H n h ω) (r n • A h))) (P n h))
    (hmgf : ∀ n h,
      ∫ ω, Real.exp (1 * dist (H n h ω) (r n • A h)) ∂(P n h) ≤ Real.exp (x n)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W := by
  have hF : ∀ n h, ∫⁻ ω, profileFactor 1 (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (Real.exp (x n)) := fun n h =>
    lintegral_profileFactor_le_ofReal_exp_of_integral_le (hDint n h) (hmgf n h)
  have hΔ : ∀ n h, ∫⁻ ω, profileDefect 1 (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (0 : ℝ) := by
    intro n h
    have hzero : (fun ω => profileDefect 1 (dist (H n h ω) (r n • A h))) =
        fun _ => (0 : ℝ≥0∞) := by
      funext ω
      simp [profileDefect, dpProfileDelta]
    rw [hzero, lintegral_zero]
    exact bot_le
  exact limsup_profileRisk_le_of_slowDiagonal (κ := 1) zero_le_one le_rfl K A J W hW hbdd hK₀
    P H hH r R x (fun _ => 0) hrpos hr hR hA hJ hx hF hΔ (by simp)

/-! ## The `κ = 0` branch -/

/-- **`κ = 0`.**  `E Δ_0(D_{n,m,h}) = E D_{n,m,h} ≤ r_n b_{n,m,R} + (r_nγ_n/2)√(d_m n)`,
so the defect rate is the *deterministic* bound, and the exponential moment is
`E e^{0} = 1` — no concentration is needed on this branch. -/
theorem limsup_profileRisk_le_of_kappa_eq_zero
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel 0 V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (r R b γ : ℕ → ℝ) (dm : ℕ → ℕ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hDint : ∀ n h,
      Integrable (fun ω => dist (H n h ω) (r n • A h)) (P n h))
    (hΔreal : ∀ n h, ∫ ω, dist (H n h ω) (r n • A h) ∂(P n h) ≤
      r n * b n + (r n * γ n / 2) * Real.sqrt ((dm n : ℝ) * (n : ℝ)))
    (hRc : Tendsto (fun n => R n ^ 2 *
      (r n * b n + (r n * γ n / 2) * Real.sqrt ((dm n : ℝ) * (n : ℝ))))
      atTop (𝓝 0)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W := by
  have hF : ∀ n h, ∫⁻ ω, profileFactor 0 (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (Real.exp ((fun _ : ℕ => (0 : ℝ)) n)) := by
    intro n h
    have hone : (fun ω => profileFactor 0 (dist (H n h ω) (r n • A h))) =
        fun _ => (1 : ℝ≥0∞) := by
      funext ω
      simp [profileFactor]
    rw [hone, lintegral_one, measure_univ]
    simp
  have hΔ : ∀ n h, ∫⁻ ω, profileDefect 0 (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (r n * b n + (r n * γ n / 2) * Real.sqrt ((dm n : ℝ) * (n : ℝ))) :=
    fun n h => lintegral_profileDefect_zero_le_ofReal_of_integral_le
      (hDint n h) (Eventually.of_forall fun _ => dist_nonneg) (hΔreal n h)
  exact limsup_profileRisk_le_of_slowDiagonal (κ := 0) le_rfl zero_le_one K A J W hW hbdd hK₀
    P H hH r R (fun _ => 0)
    (fun n => r n * b n + (r n * γ n / 2) * Real.sqrt ((dm n : ℝ) * (n : ℝ)))
    hrpos hr hR hA hJ tendsto_const_nhds hF hΔ hRc

/-! ## Closing the two nontrivial branches against the manuscript's data

The branch theorems above take the two slow-diagonal rates as hypotheses.  The
two corollaries below produce them from the manuscript's own objects:
`histogramProfileErrorBound` (`= x_{n,m,R}`) for `0 < κ < 1`, and the slow
diagonal of `eq:ambient-slow-diagonal` for `κ = 0`. -/

/-- **`0 < κ < 1`, with the manuscript's `x_{n,m,R}` in the exponent.**

This is `limsup_profileRisk_le_of_kappa_pos_lt_one` with the exponential moment
phrased against the manuscript's
`x_{n,m,R} = κ r_n b_n + (κ r_n γ_n/2)√(d_m n) + κ² n r_n² γ_n²/8`
(`histogramProfileErrorBound`) and with the two slow-diagonal rates
`x_{n,m,R} → 0`, `R_n² x_{n,m,R} → 0` supplied directly; the defect rate
`R_n²(e^{x_{n,m,R}} − 1) → 0` then follows from
`tendsto_sq_mul_exp_sub_one_of_tendsto_mul`.  The three summands of `x_{n,m,R}`
vanish along the slow diagonal, which is
`HistogramProfileTransfer.tendsto_histogramProfileErrorBound_of_summands`. -/
theorem limsup_profileRisk_le_of_kappa_pos_lt_one_of_histogramProfileErrorBound
    {κ : ℝ} (hκpos : 0 < κ) (hκ1 : κ < 1)
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (r R b γ : ℕ → ℝ) (dm : ℕ → ℕ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hDint : ∀ n h,
      Integrable (fun ω => Real.exp (κ * dist (H n h ω) (r n • A h))) (P n h))
    (hmgf : ∀ n h,
      ∫ ω, Real.exp (κ * dist (H n h ω) (r n • A h)) ∂(P n h) ≤
        Real.exp (histogramProfileErrorBound (b n) (r n) (γ n) (dm n) n κ))
    (hx : Tendsto (fun n => histogramProfileErrorBound (b n) (r n) (γ n) (dm n) n κ)
      atTop (𝓝 0))
    (hRx : Tendsto (fun n => R n ^ 2 *
      histogramProfileErrorBound (b n) (r n) (γ n) (dm n) n κ) atTop (𝓝 0))
    (hxnn : ∀ᶠ n in atTop, 0 ≤ histogramProfileErrorBound (b n) (r n) (γ n) (dm n) n κ) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W :=
  limsup_profileRisk_le_of_kappa_pos_lt_one hκpos hκ1 K A J W hW hbdd hK₀ P H hH r R
    (fun n => histogramProfileErrorBound (b n) (r n) (γ n) (dm n) n κ) hrpos hr hR hA hJ
    hx hDint hmgf
    (tendsto_sq_mul_exp_sub_one_of_tendsto_mul hx hRx hxnn)

/-- **`κ = 0`, with the defect rate produced from the slow diagonal.**

This is `limsup_profileRisk_le_of_kappa_eq_zero` with the bias slot instantiated
at the manuscript's `b_{n,m,R} = (C₀R_n/2)[a_{m_n} + ω(C₀R_n/τ_n)]` and the
rate hypothesis discharged by `tendsto_sq_mul_ambientZeroBranchDefect` from
`R_n³ a_{m_n} → 0`, `R_n³ ω(C₀R_n/τ_n) → 0` and `R_n² √(d_{m_n} n γ_n²) → 0`,
i.e. from three of the five conditions of `eq:ambient-slow-diagonal`. -/
theorem limsup_profileRisk_le_of_kappa_eq_zero_of_slowDiagonal
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {p d : ℕ}
    (K : ProfileKernel 0 V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (H : ℕ → E p → Ω → V) (hH : ∀ n h, Measurable (H n h))
    (a : ℕ → ℝ) (ω : ℝ → ℝ) (m : ℕ → ℕ) (τ γ r R : ℕ → ℝ) {C₀ : ℝ}
    (dm : ℕ → ℕ) (hrpos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n) (hRtop : Tendsto R atTop atTop)
    (hA : ∀ n h, A (r n • h) = r n • A h)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hγnn : ∀ n, 0 ≤ γ n)
    (ha : Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0))
    (hω : Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => R n ^ 2 * Real.sqrt ((dm (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
      atTop (𝓝 0))
    (hDint : ∀ n h,
      Integrable (fun ω => dist (H n h ω) (r n • A h)) (P n h))
    (hΔreal : ∀ n h, ∫ ω, dist (H n h ω) (r n • A h) ∂(P n h) ≤
      r n * ((C₀ * R n / 2) * (a (m n) + ω (C₀ * R n / τ n))) +
        (r n * γ n / 2) * Real.sqrt ((dm (m n) : ℝ) * (n : ℝ))) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K ((P n h).map (H n h)) (fun z =>
        quadraticLoss W (J h)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K A J W :=
  limsup_profileRisk_le_of_kappa_eq_zero K A J W hW hbdd hK₀ P H hH r R
    (fun n => (C₀ * R n / 2) * (a (m n) + ω (C₀ * R n / τ n))) γ
    (fun n => dm (m n)) hrpos hr hR hA hJ
    hDint hΔreal
    (tendsto_sq_mul_ambientZeroBranchDefect hRtop hr hγnn ha hω hd)

/-! ## Instantiation at `V := TangentL1 μ`

The assembly above is stated for an abstract normed space `V` with the deviation
`dist (H_{n,h}(ω)) (r_n • A h)` as a hypothesis, because the manuscript's
ambient space `E₀` is not modelled by a seminormed space anywhere in the DP
layer.  The library *does* have the concrete realization
`V := TangentL1 μ` (`FormalDP/Statistics/DensityModels/TangentL1.lean`), and the
bridge lemmas of the preceding section identify its distance with the
`ambientNorm` of representatives.  The two theorems below are therefore the
assembly at that `V`, with

* the ambient input `G_{n,h}(S) : X → ℝ` (an `Integrable`, zero-integral
  representative — see the header: for the genuine histogram input this is the
  *centred* representative),
* the tangent random variable `H_{n,h}(S) = r_n • halfTangentCoordinate (G_{n,h}(S))`
  — the manuscript's scaled input, so that `dist (H, r_n • A h) = r_n ‖G − ⟪s,h⟫‖`
  is the manuscript's `D_{n,m,h}`,
* the target `A h = halfTangentCoordinate (⟪s, h⟫)`,
* and the deviation hypothesis written *only* through `ambientNorm`:

    `∫⁻ ω, profileFactor κ (r_n · ambientNorm μ (G_{n,h}(ω) − ⟪s, h⟫)) ∂P ≤ e^{x_n}`

(the same shape for `profileDefect`).  No `dist` on an abstract `V` occurs.
`hGmeas` (measurability of the `L¹`-class map) and `hJ` (homogeneity of the
Euclidean target map) remain explicit — see the header for why — but the
homogeneity `hA : A (r_n • h) = r_n • A h` of the abstract assembly is now
*proved* (`halfTangentCoordinate_scoreDirection_smul`).

The `κ = 1` and `κ = 0` branches at `V := TangentL1 μ` are instances of
`limsup_profileRisk_le_of_slowDiagonal_tangentL1` with `c ≡ 0` (since
`Δ_1 ≡ 0`) and with the deterministic bias bound (since `e^{0} = 1`); the
abstract-`V` versions remain available as
`limsup_profileRisk_le_of_kappa_eq_one` and
`limsup_profileRisk_le_of_kappa_eq_zero`. -/

/-- **The assembly at `V := TangentL1 μ`, with the deviation as an `ambientNorm`.**
This is `limsup_profileRisk_le_of_slowDiagonal` with `V := TangentL1 μ`,
`H n h ω = r_n • halfTangentCoordinate (G n h ω)`,
`A h = halfTangentCoordinate (⟪s, h⟫)`, and the conclusion
`𝔉 = ambientScoreSliceRisk K A J W` unchanged; the `dist`-field of the abstract
version is replaced by the manuscript's `r_n · ambientNorm μ (G − ⟪s, h⟫)`
through `halfTangentCoordinate_dist_const_mul`. -/
theorem limsup_profileRisk_le_of_slowDiagonal_tangentL1
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {p d : ℕ}
    (K : ProfileKernel κ (TangentL1 μ) (E d)) (s : X → E p) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K
      ((P n h).map (fun ω => r n •
        halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω)))
      (fun z => quadraticLoss W (J h)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h)) J W := by
  let A : E p → TangentL1 μ := fun h =>
    halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h)
  let H : ℕ → E p → Ω → TangentL1 μ := fun n h ω =>
    r n • halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω)
  have hH : ∀ n h, Measurable (H n h) := fun n h => (hGmeas n h).const_smul (r n)
  have hA : ∀ n h, A (r n • h) = r n • A h := fun n h =>
    halfTangentCoordinate_scoreDirection_smul s h (r n) (hSint h) (hSm h)
  have hdist : ∀ n h ω, dist (H n h ω) (r n • A h) =
      r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y) := fun n h ω =>
    halfTangentCoordinate_dist_const_mul (G n h ω) (ambientScoreDirection s h)
      (hGint n h ω) (hSint h) (hGm n h ω) (hSm h) (le_of_lt (hrpos n))
  have hF' : ∀ n h, ∫⁻ ω, profileFactor κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (Real.exp (x n)) := by
    intro n h
    have hcongr : (fun ω => profileFactor κ (dist (H n h ω) (r n • A h))) =
        fun ω => profileFactor κ
          (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) := by
      funext ω
      rw [hdist n h ω]
    rw [hcongr]
    exact hF n h
  have hΔ' : ∀ n h, ∫⁻ ω, profileDefect κ (dist (H n h ω) (r n • A h)) ∂(P n h) ≤
      ENNReal.ofReal (c n) := by
    intro n h
    have hcongr : (fun ω => profileDefect κ (dist (H n h ω) (r n • A h))) =
        fun ω => profileDefect κ
          (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) := by
      funext ω
      rw [hdist n h ω]
    rw [hcongr]
    exact hΔ n h
  exact limsup_profileRisk_le_of_slowDiagonal hκ hκ1 K A J W hW hbdd hK₀ P H hH
    r R x c hrpos hr hR hA hJ hx hF' hΔ' hRc

/-- **The `0 < κ < 1` branch at `V := TangentL1 μ`.**  The deviation hypothesis
is now a single exponential moment in the half-`L¹` metric,

  `∫ ω, exp (κ · r_n · ambientNorm μ (G_{n,h}(ω) − ⟪s, h⟫)) ∂P ≤ exp (x_n)`,

which is exactly the shape produced by
`histogramProfileErrorControl_mgf_of_histogramInput` (with `x_n` the manuscript's
`x_{n,m,R}` and the ambient input replaced by the centred representative), and
the defect term is `((1−κ)/κ)(e^{x_n} − 1)`. -/
theorem limsup_profileRisk_le_of_kappa_pos_lt_one_tangentL1
    {κ : ℝ} (hκpos : 0 < κ) (hκ1 : κ < 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {p d : ℕ}
    (K : ProfileKernel κ (TangentL1 μ) (E d)) (s : X → E p) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hDint : ∀ n h, Integrable (fun ω => Real.exp (κ *
      (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)))) (P n h))
    (hmgf : ∀ n h, ∫ ω, Real.exp (κ *
      (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y))) ∂(P n h)
        ≤ Real.exp (x n))
    (hRxn : Tendsto (fun n => R n ^ 2 * (Real.exp (x n) - 1)) atTop (𝓝 0)) :
    limsup (fun n => ⨆ h ∈ K₀, profileRisk K
      ((P n h).map (fun ω => r n •
        halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω)))
      (fun z => quadraticLoss W (J h)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h)) J W := by
  have hnn : ∀ n h ω, 0 ≤ r n * ambientNorm μ
      (fun y => G n h ω y - ambientScoreDirection s h y) := fun n h ω =>
    mul_nonneg (le_of_lt (hrpos n)) (ambientNorm_nonneg μ _)
  have hF : ∀ n h, ∫⁻ ω, profileFactor κ
      (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)) := fun n h =>
    lintegral_profileFactor_le_ofReal_exp_of_integral_le (hDint n h) (hmgf n h)
  have hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
      (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal ((1 - κ) / κ * (Real.exp (x n) - 1)) := fun n h =>
    lintegral_profileDefect_le_ofReal_of_integral_le
      (integrable_dpProfileDelta_of_integrable_exp hκpos (hDint n h))
      (Eventually.of_forall fun ω => dpProfileDelta_nonneg hκpos.le hκ1.le (hnn n h ω))
      (integral_dpProfileDelta_le_of_mgf_le hκpos hκ1 (hDint n h) (hmgf n h))
  have hRc : Tendsto (fun n => R n ^ 2 * ((1 - κ) / κ * (Real.exp (x n) - 1)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun n => ((1 - κ) / κ) * (R n ^ 2 * (Real.exp (x n) - 1)))
        atTop (𝓝 0) := by
      simpa using hRxn.const_mul ((1 - κ) / κ)
    refine h.congr' ?_
    filter_upwards with n
    ring
  exact limsup_profileRisk_le_of_slowDiagonal_tangentL1 hκpos.le hκ1.le K s J W hW hbdd hK₀
    P G hGint hGm hGmeas hSint hSm r R x (fun n => (1 - κ) / κ * (Real.exp (x n) - 1))
    hrpos hr hR hJ hx hF hΔ hRc

/-- The original five slow-diagonal conditions make the share-one exponential
bound and its radius-weighted defect vanish. This one envelope covers every κ. -/
theorem histogramProfileErrorBound_slowDiagonal
    {a : ℕ → ℝ} {ω : ℝ → ℝ} {d m : ℕ → ℕ} {τ γ r R : ℕ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha_nn : ∀ j, 0 ≤ a j) (hω_nn : ∀ t, 0 ≤ ω t)
    (hR : Tendsto R atTop atTop) (hr : Tendsto r atTop (𝓝 1))
    (hγ : ∀ n, 0 ≤ γ n)
    (ha : Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0))
    (hω : Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
      atTop (𝓝 0))
    (hv : Tendsto (fun n => R n ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0)) :
    let x := fun n => histogramProfileErrorBound
      ((C₀ * R n / 2) * (a (m n) + ω (C₀ * R n / τ n))) (r n) (γ n) (d (m n)) n 1
    Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 2 * (Real.exp (x n) - 1)) atTop (𝓝 0) := by
  intro x
  have hbase := tendsto_sq_mul_ambientZeroBranchDefect hR hr hγ ha hω hd
  have hvar : Tendsto (fun n => (r n ^ 2 / 8) *
      (R n ^ 2 * ((n : ℝ) * γ n ^ 2))) atTop (𝓝 0) := by
    simpa using ((hr.pow 2).div_const 8).mul hv
  have hRx : Tendsto (fun n => R n ^ 2 * x n) atTop (𝓝 0) := by
    have hh := hbase.add hvar
    simp only [zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    dsimp [x, histogramProfileErrorBound]
    ring
  have hx : Tendsto x atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hR).pow 2).mul hRx
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hh
    apply hh.congr'
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    dsimp
    field_simp
  refine ⟨hx, tendsto_sq_mul_exp_sub_one_of_tendsto_mul hx hRx ?_⟩
  filter_upwards [hR.eventually_ge_atTop 0, hr.eventually (lt_mem_nhds zero_lt_one)] with n hRn hrn
  have han := ha_nn (m n)
  have hwn := hω_nn (C₀ * R n / τ n)
  have hgn := hγ n
  dsimp [x, histogramProfileErrorBound]
  positivity


end FormalDP
