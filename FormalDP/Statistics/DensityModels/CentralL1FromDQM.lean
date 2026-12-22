import FormalDP.Statistics.DensityModels.CentralL1
import FormalDP.Statistics.DQM.Basic

/-!
# Statistics / DensityModels / CentralL1FromDQM

An open-domain dominated DQM model supplies the weaker central `L¹`
interface used by the privacy-dominated arguments.  The adapter fixes one
valid center and keeps the actual density map and score visible; it does not
turn the central interface into a neighbourhood regularity assumption.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

namespace DQMDensityModel

/-- Convert an open-domain DQM model to the central `L¹` interface at a valid
parameter.  The density derivative is obtained by squaring the DQM
square-root map, while the score is viewed under the central probability law.
-/
def toCentralL1 {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U) :
    CentralL1DensityModel μ U where
  center := θ₀.val
  center_mem := θ₀.property
  open_domain := M.open_domain
  density := M.density
  measurable_density := M.measurable_density
  probability := M.probability
  densityMap := M.densityL1Map
  densityMap_eq := M.densityL1Map_coe
  score := (M.score θ₀).toFun
  derivative := M.densityL1Derivative θ₀
  derivative_eq := M.densityL1Derivative_coe θ₀
  score_integrable := MemLp.mono_exponent
    (μ := μ.withDensity fun x => M.density θ₀.val x)
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (M.score θ₀).memLp (by norm_num)
  score_centered := (M.score θ₀).centered
  frechet_remainder := by
    exact hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (M.densityL1Map_hasFDerivAt θ₀)

@[simp] theorem toCentralL1_center {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).center = θ₀.val := rfl

@[simp] theorem toCentralL1_density {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).density = M.density := rfl

@[simp] theorem toCentralL1_score {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).score = (M.score θ₀).toFun := rfl

@[simp] theorem toCentralL1_derivative {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) :
    (M.toCentralL1 θ₀).derivative = M.densityL1Derivative θ₀ := rfl

end DQMDensityModel

end FormalDP
