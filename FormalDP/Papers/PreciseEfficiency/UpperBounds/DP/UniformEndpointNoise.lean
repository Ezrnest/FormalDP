import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountProfileRiskMoving
import FormalDP.Privacy.ApproximateDPUniform
import FormalDP.Probability.ProfileNoise
import FormalDP.Statistics.Decision.Risk
import FormalDP.Statistics.Models.Categorical.CountLimits

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / UniformEndpointNoise

The finite positive-`δ` uniform endpoint is represented in `E 1` by
`uniformProfileNoise`.  This file records the equality with the actual scalar
uniform release after the original release is scaled by `δ`, and derives the
corresponding `(0, δ)` privacy certificate.  The count specialization uses
the exact `sqrt 2 / sqrt n` replacement sensitivity bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-! ## Actual raw and normalized uniform releases -/

/-- The actual scalar uniform release at the finite positive budget `δ`. -/
def uniformEndpointRawRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) (δ : ℝ) (hδ : 0 < δ) :
    Mechanism X ℝ n :=
  uniformRelease q hq δ⁻¹

/-- The normalized uniform release, represented by the unit-width profile law
on `E 1`.  The query is already in normalized coordinates. -/
def uniformEndpointNormalizedNoiseMechanism
    (q : Dataset X n → ℝ) (hq : Measurable q) :
    Mechanism X (E 1) n :=
  uniformProfileNoise.mechanism (fun S => scalarE1 (q S))
    (scalarE1_measurable.comp hq)

theorem uniformEndpointNormalizedNoiseMechanism_eq_scaledRaw
    (q : Dataset X n → ℝ) (hq : Measurable q) (δ : ℝ) (hδ : 0 < δ) :
    uniformEndpointNormalizedNoiseMechanism q hq =
      (uniformEndpointRawRelease (fun S => q S / δ) (by fun_prop) δ hδ).postprocess
        (fun x : ℝ => scalarE1 (δ * x))
        (scalarE1_measurable.comp (by fun_prop : Measurable (fun x : ℝ => δ * x))) := by
  have hext (M L : Mechanism X (E 1) n) (h : M.kernel = L.kernel) : M = L := by
    cases M
    cases L
    cases h
    rfl
  apply hext
  apply Kernel.ext
  intro S
  rw [uniformEndpointNormalizedNoiseMechanism,
    FiniteDimensionalCenteredNoise.mechanism_apply, Mechanism.postprocess_apply,
    uniformEndpointRawRelease, uniformRelease_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw]
  rw [show uniformProfileNoise.law =
      uniformHalfLaw.map (fun u : ℝ => euclideanCoordinateEquiv 1 (fun _ => u)) by rfl]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [uniformLocationLaw]
  have hg : Measurable (fun x : ℝ => scalarE1 (δ * x)) :=
    scalarE1_measurable.comp (by fun_prop)
  rw [Measure.map_map hg (by fun_prop)]
  congr 1
  funext u
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hcalc : δ * (q S / δ + δ⁻¹ * u) = q S + u := by
    field_simp
  simp only [Function.comp_apply]
  rw [hcalc]
  unfold scalarE1
  rw [add_smul]
  have he : euclideanCoordinateEquiv 1 (fun _ => u) =
      u • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [euclideanCoordinateEquiv]
  rw [he]

/-! ## Privacy -/

theorem uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_sensitivity
    (q : Dataset X n → ℝ) (hq : Measurable q) {δ : ℝ} (hδ : 0 < δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ δ) :
    IsApproxDP (uniformEndpointNormalizedNoiseMechanism q hq) 0 δ := by
  have hraw : IsApproxDP (uniformRelease q hq 1) 0 δ :=
    isApproxDP_uniformRelease_unit q hq hδ.le hsens
  have hpost := IsApproxDP.postprocess (uniformRelease q hq 1) hraw
    scalarE1 scalarE1_measurable
  have hpost' : IsApproxDP
      ((uniformEndpointRawRelease (fun S => q S / 1) (by fun_prop) 1 one_pos).postprocess
        (fun x : ℝ => scalarE1 (1 * x))
        (scalarE1_measurable.comp (by fun_prop))) 0 δ := by
    simpa [uniformEndpointRawRelease] using hpost
  rw [uniformEndpointNormalizedNoiseMechanism_eq_scaledRaw q hq 1 one_pos]
  exact hpost'

theorem uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_scaledRaw
    (q : Dataset X n → ℝ) (hq : Measurable q) {δ : ℝ} (hδ : 0 < δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ δ) :
    IsApproxDP
      ((uniformEndpointRawRelease (fun S => q S / δ) (by fun_prop) δ hδ).postprocess
        (fun x : ℝ => scalarE1 (δ * x)) (scalarE1_measurable.comp (by fun_prop))) 0 δ := by
  rw [← uniformEndpointNormalizedNoiseMechanism_eq_scaledRaw q hq δ hδ]
  exact uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_sensitivity q hq hδ hsens

/-! ## Categorical count calibration -/

theorem uniformEndpointNormalizedCount_isApproxDP_of_numeric_calibration
    (q : ℕ → CategoricalParameter 1) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hcal : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt 2 ≤ δ) :
    IsApproxDP (normalizedCategoricalCountNoiseMechanism uniformProfileNoise q n) 0 δ := by
  let f : Dataset (Option (Fin 1)) n → ℝ :=
    fun S => normalizedCategoricalCountVectorVarying q n S 0
  have hf : Measurable f := measurable_of_countable _
  have hid : (fun S => scalarE1 (f S)) =
      normalizedCategoricalCountVectorVarying q n := by
    funext S
    apply PiLp.ext
    intro i
    fin_cases i
    simp [f, scalarE1, EuclideanSpace.basisFun_apply]
  have hsens : ∀ S T : Dataset (Option (Fin 1)) n, Adjacent S T →
      |f S - f T| ≤ δ := by
    intro S T hST
    have hcoord := PiLp.norm_apply_le
      (normalizedCategoricalCountVectorVarying q n S -
        normalizedCategoricalCountVectorVarying q n T) 0
    have hh : |f S - f T| ≤ dist (normalizedCategoricalCountVectorVarying q n S)
        (normalizedCategoricalCountVectorVarying q n T) := by
      simpa [f, dist_eq_norm, Real.norm_eq_abs] using hcoord
    exact hh.trans ((normalizedCategoricalCountVectorVarying_adjacent_dist_le q n S T hST).trans hcal)
  have h := uniformEndpointNormalizedNoiseMechanism_isApproxDP_of_sensitivity
    f hf hδ hsens
  simpa only [uniformEndpointNormalizedNoiseMechanism,
    hid, normalizedCategoricalCountNoiseMechanism] using h

end FormalDP
