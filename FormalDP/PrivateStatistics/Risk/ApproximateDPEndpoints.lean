import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.PrivateStatistics.Risk.ApproximateDPUniform
import FormalDP.PrivateStatistics.Risk.ApproximateDPLaplace

/-!
# PrivateStatistics / Risk / ApproximateDPEndpoints

A total finite-budget existence interface for a unit-sensitive scalar query.
The three branches keep the zero-budget endpoints explicit: pure Laplace when
`ε>0`, uniform noise when `ε=0<δ`, and a constant mechanism at `(0,0)`.
-/

noncomputable section
open MeasureTheory
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- A unit-sensitive scalar query always admits an `(ε,δ)`-DP release for
nonnegative budgets.  The output mechanism is selected by the budget branch;
the returned privacy certificate is exact in every branch. -/
def unitSensitiveApproxDPRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) (ε δ : ℝ) :
    Mechanism X ℝ n :=
  if 0 < ε then
    laplaceRelease q hq ε⁻¹
  else if 0 < δ then
    uniformRelease q hq δ⁻¹
  else
    Mechanism.deterministic (fun _ : Dataset X n => 0) measurable_const

/-- Privacy certificate for `unitSensitiveApproxDPRelease`. -/
theorem isApproxDP_unitSensitiveApproxDPRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ 1) :
    IsApproxDP (unitSensitiveApproxDPRelease q hq ε δ) ε δ := by
  unfold unitSensitiveApproxDPRelease
  split <;> rename_i hεpos
  · exact isApproxDP_mono _
      (isApproxDP_laplaceRelease_unit q hq hεpos hsens) (le_refl ε) hδ
  · split <;> rename_i hδpos
    · exact isApproxDP_mono _
        (isApproxDP_uniformRelease_unitSensitivity_scaled q hq hδpos hsens)
        hε le_rfl
    · have hδzero : δ = 0 := le_antisymm (not_lt.mp hδpos) hδ
      subst hδzero
      exact isApproxDP_constant _ ε 0 hε (by simp)


/-- The finite risk of the endpoint release, with the query contribution
kept as an extended integral.  The branch equations are exact and inherit the
corresponding noise moments. -/
theorem unitSensitiveApproxDPRelease_risk
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q) (θ ε δ : ℝ) :
    mechanismRisk (unitSensitiveApproxDPRelease q hq ε δ) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) =
      if 0 < ε then
        (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
          ENNReal.ofReal (2 * ε⁻¹ ^ 2)
      else if 0 < δ then
        (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) +
          ENNReal.ofReal (δ⁻¹ ^ 2 / 12)
      else
        ∫⁻ _, ENNReal.ofReal ((0 - θ) ^ 2) ∂P := by
  unfold unitSensitiveApproxDPRelease
  split <;> rename_i hεpos
  · rw [mechanismRisk_laplaceRelease_additive]
  · split <;> rename_i hδpos
    · rw [mechanismRisk_uniformRelease_additive]
    · rw [mechanismRisk_deterministic _ measurable_const _ _ (by fun_prop)]
end FormalDP
end
