import FormalDP.Statistics.DensityModels.CentralL1
import FormalDP.Statistics.DensityModels.Differentiation

/-!
# Statistics / DensityModels / CentralL1FromC1

An open-domain `C¹` density-and-score model supplies the weaker central `L¹`
interface used by the privacy-dominated lower bound and by
`eq:privacy-regime-efficiency`.  The adapter fixes one valid centre `θ₀` and
keeps the actual density map visible.

This is the "`C¹` only" companion of `CentralL1FromDQM.toCentralL1`: it does
**not** assume DQM, a square-root density map, or any neighbourhood regularity
beyond what `C1DensityScoreModel` already stores, namely
`ContDiffOn ℝ 1 densityMap U` on the open set `U` and a centred `L²` score at
each parameter.

Two fields are not structural and are derived here:

* `derivative_eq` — `C1DensityScoreModel.derivative_eq` gives only the
  basis-coordinate identities
  `fderiv ℝ densityMap θ₀ (basisFun i) =ᵐ[μ] densityWeightedScore · i`.
  `l1Derivative_apply_ae` (linearity of `fderiv` together with linearity of
  `⟪·, h⟫`) upgrades them to every direction `h`, and the density factor
  `density θ₀` is retained, so the result is literally
  `fderiv ℝ densityMap θ₀ h =ᵐ[μ] fun x => (density θ₀ x : ℝ) * ⟪score θ₀ x, h⟫`.
* `frechet_remainder` — `hasFDerivAt_iff_isLittleO_nhds_zero.mp` applied to
  Fréchet differentiability of the `C¹` map at the *interior* point `θ₀`, which
  `ContDiffOn.differentiableOn` and `IsOpen.mem_nhds` provide.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

namespace C1DensityScoreModel

/-- Convert an open-domain `C¹` density-and-score model to the central `L¹`
interface at a valid parameter.  The density derivative is the Fréchet
derivative of the `L¹` density map at `θ₀`; the score is the `θ₀`-score viewed
under the central probability law `μ.withDensity (density θ₀)`. -/
def toCentralL1 {U : Set (E p)} (M : C1DensityScoreModel μ U) (θ₀ : U) :
    CentralL1DensityModel μ U where
  center := θ₀.val
  center_mem := θ₀.property
  open_domain := M.open_domain
  density := M.density
  measurable_density := M.measurable_density
  probability := M.probability
  densityMap := M.densityMap
  densityMap_eq := M.densityMap_eq
  score := (M.score θ₀).toFun
  derivative := fderiv ℝ M.densityMap θ₀.val
  derivative_eq := fun h =>
    (l1Derivative_apply_ae (fderiv ℝ M.densityMap θ₀.val)
      (densityWeightedScore (M.density θ₀.val) (M.score θ₀))
      (M.derivative_eq θ₀) h).trans
      (Filter.Eventually.of_forall fun x => by
        simp only [densityWeightedScore, real_inner_smul_left])
  score_integrable := MemLp.mono_exponent
    (μ := μ.withDensity fun x => M.density θ₀.val x)
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (M.score θ₀).memLp (by norm_num)
  score_centered := (M.score θ₀).centered
  frechet_remainder :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (((M.smooth.differentiableOn (by norm_num)) θ₀.val θ₀.property).differentiableAt
        (M.open_domain.mem_nhds θ₀.property)).hasFDerivAt

@[simp] theorem toCentralL1_center {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).center = θ₀.val := rfl

@[simp] theorem toCentralL1_density {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).density = M.density := rfl

@[simp] theorem toCentralL1_densityMap {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).densityMap = M.densityMap := rfl

@[simp] theorem toCentralL1_score {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).score = (M.score θ₀).toFun := rfl

/-- The central density derivative *is* the Fréchet derivative of the `C¹`
density map at `θ₀`.  Unlike `CentralL1FromDQM`, no square-root density map is
involved, so this identification is definitional. -/
@[simp] theorem toCentralL1_derivative {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).derivative = fderiv ℝ M.densityMap θ₀.val := rfl

end C1DensityScoreModel

end FormalDP
