import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramInput
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRiskTransfer

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramEstimatorPrivacy

The privacy declaration for the attaining estimator
`eq:privacy-regime-attaining-estimator` uses
the following conditional release,

  `ψ̂_n = ψ(θ₀) + (1/τ_n) · Π_{R_n}(Z_{n,m}/r_n)`,   `Z_{n,m} | X_{1:n} ~ K_{r_n H_{n,m}}`,

which the manuscript obtains with the one-liner "This estimator is exactly
`(ε_n, δ_n)`-DP": the release `Z_{n,m}` is `(ε_n, δ_n)`-DP by
`prop:finite-histogram-profile-release`, and the remaining operations
(`z ↦ z/r_n`, the radial clip `Π_{R_n}`, `z ↦ ψ(θ₀) + (1/τ_n) • z`) are
**deterministic and measurable**, so the privacy budget survives by
post-processing.

## What the manuscript's pieces are here

* The DP release is `isApproxDP_histogramInput_of_center`
  (`UpperBounds/DP/HistogramInput.lean`): with the partition, the cell
  probabilities of the center law, the centering and the single-record
  sensitivity all produced from the model, the mechanism
  `K.mechanism (fun S ↦ r • H_n(S))` is `(ε,δ)`-DP whenever the scaled
  sensitivity `r γ` is below `dpCalibratedEta κ ε δ`.  This is used verbatim;
  nothing about the partition or the sensitivity is reproved.
* Deterministic post-processing is `IsApproxDP.postprocess`
  (`Privacy/ApproximateDP.lean`).
* The clip `Π_{R_n}` is `weightedRadialClip W 0 ρ`, i.e. the radial clip of
  `PrivateStatistics/Risk/Minimax.lean` in the loss-weighted seminorm
  `‖·‖_W`, applied to the rescaled release `r⁻¹ • z`.

## Choice of the clipping radius

The manuscript clips into `𝓑_R = {z : ‖z‖_W ≤ Λ_J R}` with
`Λ_J = 1 + sup_{h ∈ K₀} ‖J h‖_W`.  In this repository that is
`readoutRadius J W K₀`
(`UpperBounds/DP/HistogramRiskTransfer.lean`), so the correct radius is

  `ρ = readoutRadius B W K₀ * R_n`   (with `J = B` the target derivative),

and `isApproxDP_histogramEstimator_readoutRadius_of_center` below is stated
with exactly that radius.  The general theorem keeps `ρ` as a free real so
that a caller using another (larger) clipping radius, or the unscaled radius
`R_n` itself, can still apply it; the DP statement is insensitive to the
choice of `ρ`, only the risk statement is not.

## Degenerate indices

The manuscript uses a data-independent output when `η_n = 0`. The actual
estimator definition already has this behavior: at zero calibration ratio its
inverse rescaling is zero, and at zero normalization scale its final displacement
is zero. The corresponding kernel equalities are
`histogramProfileEstimator_zero_ratio` and `histogramProfileEstimator_zero_scale`.
With the manuscript calibration, `γ_n = 0` implies `τ_n = 0`; otherwise
`η_n = 0` implies `r_n = 0`. The model implementation combines these cases and
retains exact original-budget privacy at every index.
The generic constant-fallback sequence interface remains available below.

## What is *not* here

`histogramProfileEstimator` records the actual mechanism from any center
probability law and positive-mass partition. Its exact risk and τ² normalization
use this same mechanism and kernel, without a finite-risk assumption.
The statistical selection of partitions and windows remains separate: `isApproxDP_estimatorSequence_constFallback` only assembles
a family of already-postprocessed estimator mechanisms with the constant
fallback, so that no particular parametrisation of the model in `n` is imposed
here.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ} {m : ℕ}

/-! ## The estimator map and its measurability

`ψ̂ = ψ(θ₀) + τ⁻¹ • Π_ρ(r⁻¹ • ·)` is the composition of three measurable maps:
the rescaling `r⁻¹ • ·`, the weighted radial clip, and the affine map
`z ↦ ψ(θ₀) + τ⁻¹ • z`.  -/

/-- The deterministic post-processing that turns the rescaled profile release
`Z/r` into the manuscript's estimator `ψ(θ₀) + (1/τ) Π_ρ(Z/r)`.  The clip is
the loss-weighted radial clip of radius `ρ` centred at `0`. -/
def histogramEstimatorPostprocess (W : E m →L[ℝ] E m) (c : E m)
    (τ r ρ : ℝ) : E m → E m :=
  fun z => c + τ⁻¹ • weightedRadialClip W 0 ρ (r⁻¹ • z)

/-- The estimator post-processing is measurable.  Note that `r = 0` is allowed:
`r⁻¹ = 0` is Lean's junk value and the map is still measurable (and constant in
`z` up to the clip of `0`). -/
theorem measurable_histogramEstimatorPostprocess
    (W : E m →L[ℝ] E m) (c : E m) (τ r ρ : ℝ) :
    Measurable (histogramEstimatorPostprocess W c τ r ρ) :=
  measurable_const.add <|
    (measurable_const_smul τ⁻¹).comp <|
      (weightedRadialClip_measurable W 0 ρ).comp (measurable_const_smul r⁻¹)

/-- The original scaled profile release followed by radial clipping and the
physical target readout; no statistical regularity is built into this definition. -/
def histogramProfileEstimator
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (γ r : ℝ) (W : E ℓ →L[ℝ] E ℓ) (c : E ℓ) (τ ρ : ℝ) (n : ℕ) :
    Mechanism X (E ℓ) n :=
  (K.mechanism (fun S : Dataset X n => r •
      histogramTangentInput f hf (fun c => (P₀ (f ⁻¹' {c})).toReal)
        (fun _ => rfl)
        (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ S)
    ((measurable_histogramTangentInput f hf _ (fun _ => rfl)
      (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ).const_smul r)).postprocess
    (histogramEstimatorPostprocess W c τ r ρ)
    (measurable_histogramEstimatorPostprocess W c τ r ρ)

/-- A zero calibration ratio makes the actual histogram estimator exactly
constant, independently of the profile kernel. -/
theorem histogramProfileEstimator_zero_ratio
    {X : Type*} [MeasurableSpace X] {d ℓ n : ℕ}
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (γ : ℝ) (W : E ℓ →L[ℝ] E ℓ) (c : E ℓ) (τ ρ : ℝ) (S : Dataset X n) :
    (histogramProfileEstimator P₀ f hf hp K γ 0 W c τ ρ n).kernel S =
      Measure.dirac c := by
  unfold histogramProfileEstimator
  rw [Mechanism.postprocess_apply, ProfileKernel.mechanism_apply]
  have hh : histogramEstimatorPostprocess W c τ 0 ρ = fun _ => c := by
    funext z
    simp [histogramEstimatorPostprocess, weightedRadialClip]
  rw [hh]
  simp


/-- A zero normalization scale makes the actual histogram estimator constant. -/
theorem histogramProfileEstimator_zero_scale
    {X : Type*} [MeasurableSpace X] {d ℓ n : ℕ}
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (γ r : ℝ) (W : E ℓ →L[ℝ] E ℓ) (c : E ℓ) (ρ : ℝ) (S : Dataset X n) :
    (histogramProfileEstimator P₀ f hf hp K γ r W c 0 ρ n).kernel S =
      Measure.dirac c := by
  unfold histogramProfileEstimator
  rw [Mechanism.postprocess_apply, ProfileKernel.mechanism_apply]
  have hh : histogramEstimatorPostprocess W c 0 r ρ = fun _ => c := by
    funext z
    simp [histogramEstimatorPostprocess]
  rw [hh]
  simp

/-- Exact original-budget privacy for the same estimator, including zero scales. -/
theorem histogramProfileEstimator_isApproxDP
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    {γ r ε δ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ)
    (W : E ℓ →L[ℝ] E ℓ) (c : E ℓ) (τ ρ : ℝ) (n : ℕ) :
    IsApproxDP (histogramProfileEstimator P₀ f hf hp K γ r W c τ ρ n) ε δ :=
  IsApproxDP.postprocess _
    (isApproxDP_histogramInput P₀ f hf hp hκ hκ1 K hr hγ hε hδ hcal n)
    _ (measurable_histogramEstimatorPostprocess W c τ r ρ)

/-- The actual mechanism risk equals the risk under the law of this same
profile release, without finite-risk or sampling-regularity assumptions. -/
theorem histogramProfileEstimator_risk
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (γ r : ℝ) (W : E ℓ →L[ℝ] E ℓ) (c t : E ℓ) (τ ρ : ℝ)
    (Q : Measure (Dataset X n)) :
    mechanismRisk (histogramProfileEstimator P₀ f hf hp K γ r W c τ ρ n)
        Q (quadraticLoss W t) =
      ∫⁻ z, quadraticLoss W t (histogramEstimatorPostprocess W c τ r ρ z)
        ∂((Q.map (fun S => r • histogramTangentInput f hf
          (fun c => (P₀ (f ⁻¹' {c})).toReal) (fun _ => rfl)
          (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ S)).bind K.kernel) := by
  unfold histogramProfileEstimator
  rw [mechanismRisk_postprocess _ _ _ Q _ (measurable_quadraticLoss W t),
    K.mechanismRisk_eq_profileRisk_map _ _ Q _
      ((measurable_quadraticLoss W t).comp (measurable_histogramEstimatorPostprocess W c τ r ρ)),
    profileRisk_eq_bind K _ _
      ((measurable_quadraticLoss W t).comp (measurable_histogramEstimatorPostprocess W c τ r ρ))]
  rfl

/-- Exact τ² normalization of the actual estimator risk. Only the algebraic
inverse readout requires τ ≠ 0; risk values may be infinite. -/
theorem histogramProfileEstimator_normalizedRisk
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (γ r : ℝ) (W : E ℓ →L[ℝ] E ℓ) (c t : E ℓ) (τ ρ : ℝ) (hτ : τ ≠ 0)
    (Q : Measure (Dataset X n)) :
    ENNReal.ofReal (τ ^ 2) *
      mechanismRisk (histogramProfileEstimator P₀ f hf hp K γ r W c τ ρ n)
        Q (quadraticLoss W t) =
      ∫⁻ z, quadraticLoss W (τ • (t - c))
        (weightedRadialClip W 0 ρ (r⁻¹ • z))
        ∂((Q.map (fun S => r • histogramTangentInput f hf
          (fun c => (P₀ (f ⁻¹' {c})).toReal) (fun _ => rfl)
          (fun c => ENNReal.toReal_ne_zero.mpr ⟨hp c, measure_ne_top _ _⟩) γ S)).bind K.kernel) := by
  rw [histogramProfileEstimator_risk]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← centeredScaledReadout_quadraticLoss c t
    (histogramEstimatorPostprocess W c τ r ρ z) τ W]
  congr 1
  simp [centeredScaledReadout, histogramEstimatorPostprocess, smul_smul, hτ]

/-! ## The privacy declaration for the estimator

`IsApproxDP.postprocess` applied to `isApproxDP_histogramInput_of_center`.  The
only work is bookkeeping: reproducing the mechanism of the release exactly and
discharging the measurability of the estimator map.  -/

/-- **`eq:privacy-regime-attaining-estimator` is exactly `(ε,δ)`-DP.**
The release `K.mechanism (fun S ↦ r • H_n(S))` of the finite-histogram profile
proposition is `(ε,δ)`-DP once the scaled sensitivity `r γ` is below
`dpCalibratedEta κ ε δ`; post-processing it by the estimator map
`histogramEstimatorPostprocess W (ψ θ₀) τ r ρ` preserves the budget.  The
clipping radius `ρ` is a free real; see
`isApproxDP_histogramEstimator_readoutRadius_of_center` for the manuscript's
`Λ_J R`. -/
theorem isApproxDP_histogramEstimator_of_center
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (TangentL1 (M.centerLaw θ₀)) (E m))
    {r γ ε δ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ) (n : ℕ)
    (ψ : E p → E m) (W : E m →L[ℝ] E m) (ρ τ : ℝ) :
    IsApproxDP
      ((K.mechanism (fun S : Dataset X n => r •
            histogramTangentInput f hf (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal)
              (fun _ => rfl)
              (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ S)
          ((measurable_histogramTangentInput f hf _ (fun _ => rfl)
            (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ).const_smul r)).postprocess
        (histogramEstimatorPostprocess W (ψ (θ₀ : E p)) τ r ρ)
        (measurable_histogramEstimatorPostprocess W (ψ (θ₀ : E p)) τ r ρ))
      ε δ := by
  exact histogramProfileEstimator_isApproxDP (M.centerLaw θ₀) f hf hpos hκ hκ1 K
    hr hγ hε hδ hcal W (ψ (θ₀ : E p)) τ ρ n

/-- The same declaration with the manuscript's clipping radius.  The output
ball is `𝓑_R = {z : ‖z‖_W ≤ Λ_J R}` with `Λ_J = readoutRadius B W K₀`
(`= 1 + sup_{h ∈ K₀} ‖B h‖_W`), so the clip radius passed to
`weightedRadialClip` is `readoutRadius B W K₀ * R`. -/
theorem isApproxDP_histogramEstimator_readoutRadius_of_center
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (TangentL1 (M.centerLaw θ₀)) (E m))
    {r γ ε δ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ) (n : ℕ)
    (ψ : E p → E m) (W : E m →L[ℝ] E m) (B : E p →L[ℝ] E m)
    (K₀ : Set (E p)) (R τ : ℝ) :
    IsApproxDP
      ((K.mechanism (fun S : Dataset X n => r •
            histogramTangentInput f hf (fun c => (M.centerLaw θ₀ (f ⁻¹' {c})).toReal)
              (fun _ => rfl)
              (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ S)
          ((measurable_histogramTangentInput f hf _ (fun _ => rfl)
            (fun c => ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩) γ).const_smul r)).postprocess
        (histogramEstimatorPostprocess W (ψ (θ₀ : E p)) τ r (readoutRadius B W K₀ * R))
        (measurable_histogramEstimatorPostprocess W (ψ (θ₀ : E p)) τ r
          (readoutRadius B W K₀ * R)))
      ε δ :=
  isApproxDP_histogramEstimator_of_center M θ₀ f hf hpos hκ hκ1 K hr hγ hε hδ hcal n
    ψ W (readoutRadius B W K₀ * R) τ

/-! ## The constant-estimator fallback and the full-sequence declaration

At the finitely many indices with `η_n = 0` the manuscript replaces the whole
estimator by a fixed data-independent output.  A constant mechanism is DP for
free, so the sequence declaration only needs the index set of the
non-degenerate indices. -/

/-- A constant (data-independent) mechanism is `(ε,δ)`-DP whenever `ε ≥ 0`.
No hypothesis on `δ` is needed: the two fibers of the kernel are the same
measure, so the inequality is `μ A ≤ e^ε · μ A + ofReal δ`. -/
theorem isApproxDP_deterministic_const (c : Z) {ε δ : ℝ} (hε : 0 ≤ ε) :
    IsApproxDP (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const) ε δ := by
  intro S T _ A hA
  have hS : (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const).kernel S A
      = Measure.dirac c A := by
    rw [Mechanism.deterministic_apply]
  have hT : (Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const).kernel T A
      = Measure.dirac c A := by
    rw [Mechanism.deterministic_apply]
  rw [hS, hT]
  calc Measure.dirac c A
      = Measure.dirac c A * 1 := (mul_one _).symm
    _ ≤ Measure.dirac c A * approxDPFactor ε := mul_le_mul_right (approxDPFactor_ge_one hε) _
    _ = approxDPFactor ε * Measure.dirac c A := mul_comm _ _
    _ ≤ approxDPFactor ε * Measure.dirac c A + approxDPDefect δ := le_add_right le_rfl

/-- **The full-sequence privacy declaration.**  Let `T` be the set of
non-degenerate indices (in the manuscript, `T = {n : η_n ≠ 0}`, i.e.
`r_n γ_n > 0`) and let `c` be the fixed data-independent output used off `T`.
If at every `n ∈ T` the estimator mechanism `est n` — typically
`(K_n.mechanism …).postprocess (histogramEstimatorPostprocess …) …` from
`isApproxDP_histogramEstimator_of_center` — is `(ε_n, δ_n)`-DP, then the
sequence "use `est n` on `T`, the constant estimator off `T`" is
`(ε_n, δ_n)`-DP for every `n`. -/
theorem isApproxDP_estimatorSequence_constFallback
    {ε δ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (T : Set ℕ) (c : Z) (est : ∀ n, Mechanism X Z n)
    (hmain : ∀ n, n ∈ T → IsApproxDP (est n) (ε n) (δ n)) :
    ∀ n, IsApproxDP (if n ∈ T then est n
      else Mechanism.deterministic (fun _ : Dataset X n => c) measurable_const) (ε n) (δ n) := by
  intro n
  by_cases hn : n ∈ T
  · simpa only [ite_eq_left hn] using hmain n hn
  · simpa only [ite_eq_right hn] using isApproxDP_deterministic_const c (hε n)

end FormalDP
