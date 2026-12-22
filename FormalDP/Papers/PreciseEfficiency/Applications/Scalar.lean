import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information
import FormalDP.Papers.PreciseEfficiency.Extensions.DifferentiableTarget

/-!
# One-dimensional regular families and scalar targets

Manuscript `prop:1d-matching`. The scalar supremum and endpoint formulas
are proved in Reductions/Scalar. This module connects them to actual target risk.
-/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E 1)} (M : DQMDensityModel μ U)
theorem scalarTarget_local_minimax (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (ψ : E 1 → E 1) (d : ℝ)
    (hd : HasFDerivAt ψ (d • ContinuousLinearMap.id ℝ (E 1)) θ₀.val)
    (hI : (operatorMatrix 1 (fisherInformation (M.score θ₀))).PosDef)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ)*Real.sqrt
        (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) ψ n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (d^2 / scalarUnifiedInformation (M.score θ₀) β))) := by
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hp : operatorMatrix 1 (pullbackWeight (d • ContinuousLinearMap.id ℝ (E 1))
      (ContinuousLinearMap.id ℝ (E 1))) = d^2 • 1 := by
    have he : pullbackWeight (d • ContinuousLinearMap.id ℝ (E 1))
        (ContinuousLinearMap.id ℝ (E 1)) = d^2 • ContinuousLinearMap.id ℝ (E 1) := by
      ext x i
      simp [pullbackWeight, pow_two, mul_assoc]
    rw [he, map_smul, hid]
  obtain ⟨R, hR, hr, hl⟩ := M.exists_differentiableTarget_local_minimax θ₀ hC1 ψ _ hd _ hw
    hI ρ hρ hbudget hβ hshare
  rw [hp, scalar_unifiedConstant_eq_information (M.score θ₀) d hI hβ] at hl
  exact ⟨R, hR, hr, hl⟩
end FormalDP.DQMDensityModel
