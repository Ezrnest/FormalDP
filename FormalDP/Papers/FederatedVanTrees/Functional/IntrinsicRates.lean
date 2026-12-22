import FormalDP.Statistics.Models.SobolevDifferences
import FormalDP.Papers.FederatedVanTrees.Regression.SobolevRegression
import FormalDP.Papers.FederatedVanTrees.Functional.IndependentCurves
import FormalDP.Papers.FederatedVanTrees.Functional.CommonCurves

/-!
# IV.8 and spatial L² curve variants with an intrinsic difference norm

All three lower bounds use only the orthonormal coefficient balls.
Here the norm is computed directly on the cube, including its L² term.
The difference order is the least integer strictly above the smoothness.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open FedRate Resolution TrigonometricSystem Sobolev SobolevRegression CurveRates

namespace IntrinsicRates
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {C R α B σ c : ℝ} {d k : ℕ}

section
variable (hσ : 0 < σ) (hc : 0 ≤ c) (hd : 0 < d) (hα : 0 < α) (hR : 0 < R)
    {Q : ι → Measure (Box d)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform d)

include hσ hc hd hα hR hQ

/-- Proposition IV.8 with the in-domain norm. -/
theorem regression (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (intrinsicConstant d α) c C)) ≤
      minimax n ρ Q σ (intrinsicBall d α R) :=
  general_of_blocks hσ hc hR (intrinsic_blocks hd hα R) (intrinsicConstant_pos d hα) hQ n hρ hC

theorem regression_homogeneous (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant (intrinsicConstant d α) c C)) *
      minimax (fun _ => N) (fun _ => ε) Q σ (intrinsicBall d α R) :=
  homogeneous_of_blocks hσ hc hd hα hR (intrinsic_blocks hd hα R)
    (intrinsicConstant_pos d hα) hQ N hε hC

end

def cost (α R : ℝ) := intrinsicConstant 1 α / R^2

theorem cost_pos (hα : 0 < α) (hR : 0 < R) : 0 < cost α R :=
  div_pos (intrinsicConstant_pos 1 hα) (sq_pos_of_pos hR)

def independentFactor (α R B c C : ℝ) := Resolution.constant (cost α R) (c + variation B) C

def commonFactor (α R B C : ℝ) := Resolution.constant (cost α R) (variation B) C

variable (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)

section
variable (hc : 0 ≤ c) {Q : ι → Measure (Box 1)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform 1)

include hα hR hB hc hQ

/-- Independent design under spatial L² control for means with an intrinsic difference bound. -/
theorem independent (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R B c C)) ≤ independentRiskOn (intrinsicBall 1 α R) B Q k n ρ :=
  independent_general_of_blocks (intrinsic_interval (by linarith : 0 < α) R)
    (cost_pos (by linarith) hR) hα hB hc hQ k n hρ hC

theorem independent_homogeneous (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (independentFactor α R B c C)) *
        independentRiskOn (intrinsicBall 1 α R) B Q (fun _ => k) (fun _ => N) (fun _ => ε) :=
  independent_homogeneous_of_blocks (intrinsic_interval (by linarith : 0 < α) R)
    (cost_pos (by linarith) hR) hα hB hc hQ k N hε hC

end

theorem grid_exact (hα : 0 < α) (hB : 0 ≤ B)
    (R : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal (R^2 / intrinsicConstant 1 α / ((k+1 : ℕ) : ℝ)^(2 * α)) ≤
      commonRiskOn (intrinsicBall 1 α R) B t n ρ := by
  have hc := intrinsicConstant_pos 1 hα
  have hs := intrinsic_interval hα R
  rw [one_div, inv_div] at hs
  exact grid_exact_of_blocks hs (by positivity) hB t n ρ

include hα hR hB

/-- Common design under spatial L² control for an arbitrary grid. -/
theorem common (hk : 0 < k) (γ : ℝ) (t : Fin k → Box 1) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (⨆ p : ℕ, ⨆ _ : 0 < p, ⨆ _ : (p : ℝ) ≤ γ * k,
        ENNReal.ofReal (((p : ℝ)^(2 * α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹)) ≤
      ENNReal.ofReal (cost α R * (2 : ℝ)^(2 * α) + commonFactor α R B C) *
        commonRiskOn (intrinsicBall 1 α R) B t n ρ :=
  common_general_of_blocks (intrinsic_interval (by linarith : 0 < α) R)
    (cost_pos (by linarith) hR) hα hB hk γ t n hρ hC

theorem common_homogeneous (hk : 0 < k) (t : Fin k → Box 1) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2 * α / (2 * α + 1)))) ≤
      ENNReal.ofReal (commonMultiplierOn α (cost α R) (commonFactor α R B C)) *
        commonRiskOn (intrinsicBall 1 α R) B t (fun _ : ι => N) (fun _ => ε) :=
  common_homogeneous_of_blocks (intrinsic_interval (by linarith : 0 < α) R)
    (cost_pos (by linarith) hR) hα hB hk t N hε hC

end IntrinsicRates
end FormalDP
end
