import FormalDP.Statistics.Models.SobolevWeak
import FormalDP.Papers.FederatedVanTrees.Regression.SobolevRegression
import FormalDP.Papers.FederatedVanTrees.Functional.IndependentCurves
import FormalDP.Papers.FederatedVanTrees.Functional.CommonCurves

/-!
# IV.8 and spatial L² curve variants on the Sobolev–Slobodeckij ball

The regression experiment, both curve experiments and the public grid
use weak derivatives and the Euclidean Gagliardo seminorm. The common
grid lower bound allows arbitrary locations and repetitions.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open FedRate Resolution TrigonometricSystem Sobolev SobolevRegression CurveRates

namespace WeakSobolevRates
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {C R α B σ c : ℝ} {d k : ℕ}

/-- The zero function attains the radius bound in each of the three
experiments, irrespective of budgets and sampling frequencies. -/
theorem radius_bound {Θ : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) {S : Set Θ} {ν : Θ → (i : ι) → Measure (Y i)}
    [∀ θ i, IsProbabilityMeasure (ν θ i)] {f : Θ → RegressionFunction (uniform d)}
    (h : Set.MapsTo f S (weakBall d α R)) : risk n ρ S ν f ≤ ENNReal.ofReal (R^2) := by
  haveI prob (θ : Θ) (i : ι) : IsProbabilityMeasure (iidLaw (ν θ i) (n i)) :=
    iidLaw_isProbability _ _
  unfold risk
  apply federatedMinimaxRisk_le_const hρ 0
  intro θ hθ
  simpa only [zero_sub,norm_neg] using weakBall_norm (h hθ)

theorem regression_upper (α R σ : ℝ) (Q : ι → Measure (Box d)) [∀ i, IsProbabilityMeasure (Q i)]
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    minimax n ρ Q σ (weakBall d α R) ≤ ENNReal.ofReal (R^2) := by
  haveI prob (f : RegressionFunction (uniform d)) (i : ι) :
      IsProbabilityMeasure (FeatureRegression.law (Q i) σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (FeatureRegression.observe_measurable f.measurable).aemeasurable).mpr inferInstance
  unfold minimax
  exact radius_bound n hρ (α := α) (fun _ hf => hf)

theorem independent_upper (α R B : ℝ) (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    independentRiskOn (weakBall 1 α R) B Q k n ρ ≤ ENNReal.ofReal (R^2) := by
  unfold independentRiskOn
  exact radius_bound n hρ (α := α) (fun _ hf => hf.1)

theorem common_upper (α R B : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    commonRiskOn (weakBall 1 α R) B t n ρ ≤ ENNReal.ofReal (R^2) := by
  unfold commonRiskOn
  exact radius_bound n hρ (α := α) (fun _ hf => hf.1)

section
variable (hσ : 0 < σ) (hc : 0 ≤ c) (hd : 0 < d) (hα : 0 < α) (hR : 0 < R)
include hσ hc hd hR

/-- IV.8 for record-specific design laws on the in-domain Sobolev ball. -/
theorem regression_records (hα : 0 ≤ α) {n : ι → ℕ}
    {D : (i : ι) → Fin (n i) → Measure (Box d)} [∀ i j, IsProbabilityMeasure (D i j)]
    (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (weakConstant d α) c C)) ≤
      recordMinimax n ρ D σ (weakBall d α R) :=
  general_records hσ hc hR (weak_blocks hd hα R) (weakConstant_pos d hα) hD hρ hC

include hα in
theorem regression_records_homogeneous {N : ℕ} {D : ι → Fin N → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant (weakConstant d α) c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ (weakBall d α R) :=
  homogeneous_records hσ hc hd hα hR (weak_blocks hd hα.le R)
    (weakConstant_pos d hα.le) hD hε hC

/-- IV.8 on the in-domain ball with dimension dependence explicit.
For α below one the radius in the denominator is exactly R. -/
theorem regression_uniform (hα : 0 ≤ α) {n : ι → ℕ}
    {D : (i : ι) → Fin (n i) → Measure (Box d)} [∀ i j, IsProbabilityMeasure (D i j)]
    (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / (weakRadius d α R)^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (Sobolev.weakBound α) c C)) ≤
      recordMinimax n ρ D σ (weakBall d α R) :=
  general_records hσ hc (weakRadius_pos hd _ hR) (weak_blocks_uniform hd hα R)
    (Sobolev.weakBound_pos hα) hD hρ hC

include hα in
/-- The same radius controls both terms of the homogeneous rate.
Neither integer rounding nor the privacy constant depends on d. -/
theorem regression_homogeneous_uniform {N : ℕ} {D : ι → Fin N → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    let A := weakRadius d α R
    min (ENNReal.ofReal (A^2))
      ((ENNReal.ofReal A) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal A) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α) * Resolution.constant (Sobolev.weakBound α) c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ (weakBall d α R) :=
  homogeneous_uniform hσ hc hd hα (weakRadius_pos hd _ hR) (weak_blocks_uniform hd hα.le R)
    (Sobolev.weakBound_pos hα.le) hD hε hC

variable
    {Q : ι → Measure (Box d)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform d)

include hQ

/-- Proposition IV.8 with the in-domain norm. -/
theorem regression (hα : 0 ≤ α) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (weakConstant d α) c C)) ≤
      minimax n ρ Q σ (weakBall d α R) :=
  general_of_blocks hσ hc hR (weak_blocks hd hα R) (weakConstant_pos d hα) hQ n hρ hC

include hα in
theorem regression_homogeneous (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant (weakConstant d α) c C)) *
      minimax (fun _ => N) (fun _ => ε) Q σ (weakBall d α R) :=
  homogeneous_of_blocks hσ hc hd hα hR (weak_blocks hd hα.le R)
    (weakConstant_pos d hα.le) hQ N hε hC

end

def cost (α R : ℝ) := weakConstant 1 α / R^2

theorem cost_pos (hα : 0 < α) (hR : 0 < R) : 0 < cost α R :=
  div_pos (weakConstant_pos 1 hα.le) (sq_pos_of_pos hR)

def independentFactor (α R B c C : ℝ) := Resolution.constant (cost α R) (c + variation B) C

def commonFactor (α R B C : ℝ) := Resolution.constant (cost α R) (variation B) C

variable (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)

section
variable (hc : 0 ≤ c) {Q : ι → Measure (Box 1)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform 1)

include hα hR hB hc hQ

/-- Independent design under spatial L² control for means with a weak derivative bound. -/
theorem independent (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p : ℝ)^(2 * α) +
      ∑ i, independentPrecision (2 * α) p (k i) (n i) (ρ i))⁻¹ /
      independentFactor α R B c C)) ≤ independentRiskOn (weakBall 1 α R) B Q k n ρ :=
  independent_general_of_blocks (weak_interval (by linarith : 0 ≤ α) R)
    (cost_pos (by linarith) hR) hα hB hc hQ k n hρ hC

theorem independent_homogeneous (k N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ +
      (ENNReal.ofReal (m * k * N)) ^ (-(2 * α / (2 * α + 1))) +
      (ENNReal.ofReal (ε * m * k * (N : ℝ)^2)) ^ (-(α / (α + 1))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2))⁻¹) ≤
      ENNReal.ofReal (independentMultiplier α (independentFactor α R B c C)) *
        independentRiskOn (weakBall 1 α R) B Q (fun _ => k) (fun _ => N) (fun _ => ε) :=
  independent_homogeneous_of_blocks (weak_interval (by linarith : 0 ≤ α) R)
    (cost_pos (by linarith) hR) hα hB hc hQ k N hε hC

end

theorem grid_exact (hα : 0 ≤ α) (hB : 0 ≤ B)
    (R : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (ρ : ι → ℝ) :
    ENNReal.ofReal (R^2 / weakConstant 1 α / ((k+1 : ℕ) : ℝ)^(2 * α)) ≤
      commonRiskOn (weakBall 1 α R) B t n ρ := by
  have hc := weakConstant_pos 1 hα
  have hs := weak_interval hα R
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
        commonRiskOn (weakBall 1 α R) B t n ρ :=
  common_general_of_blocks (weak_interval (by linarith : 0 ≤ α) R)
    (cost_pos (by linarith) hR) hα hB hk γ t n hρ hC

theorem common_homogeneous (hk : 0 < k) (t : Fin k → Box 1) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2 * α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2 * α / (2 * α + 1)))) ≤
      ENNReal.ofReal (commonMultiplierOn α (cost α R) (commonFactor α R B C)) *
        commonRiskOn (weakBall 1 α R) B t (fun _ : ι => N) (fun _ => ε) :=
  common_homogeneous_of_blocks (weak_interval (by linarith : 0 ≤ α) R)
    (cost_pos (by linarith) hR) hα hB hk t N hε hC

end WeakSobolevRates
end FormalDP
end
