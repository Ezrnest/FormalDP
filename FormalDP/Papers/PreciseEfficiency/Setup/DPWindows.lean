import FormalDP.Statistics.DensityModels.TangentL1

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace FormalDP
namespace CentralL1DensityModel

/-- The q₀-window specialization of the abstract set-membership condition.
The set is written in the original parameter subtype, so all displayed points
are valid model parameters while the radius is the half-L¹ tangent norm. -/
def scoreHalfTangentWindow
    {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X}
    {U : Set (E p)} (M₀ : CentralL1DensityModel μ U)
    (R : ℕ → ℝ) (τ : ℕ → ℝ) (n : ℕ) : Set U :=
  {θ | ∃ u : E p,
    ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n ∧
    θ.val = M₀.center + (τ n)⁻¹ • u}

theorem eventually_localLine_mem_scoreHalfTangentWindow
    {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X}
    {U : Set (E p)} (M₀ : CentralL1DensityModel μ U) (h : E p)
    (R τ : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hτ : Tendsto τ atTop atTop) :
    ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹ ∈
        M₀.scoreHalfTangentWindow R τ n := by
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hτ
  have hline : ∀ᶠ n in atTop,
      (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h
        ((τ n)⁻¹)).val = M₀.center + (τ n)⁻¹ • h := by
    exact hinv.eventually (M₀.parameterLine_eventually_eq h)
  have hbound : ∀ᶠ n in atTop,
      ‖M₀.scoreHalfTangentCoordinate h‖ ≤ R n :=
    hR.eventually_ge_atTop _
  filter_upwards [hline, hbound] with n hn hRn
  exact ⟨h, hRn, hn⟩


end CentralL1DensityModel
end FormalDP
