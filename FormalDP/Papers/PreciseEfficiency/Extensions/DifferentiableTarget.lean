import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.EfficiencyConstant
import FormalDP.PrivateStatistics.Risk.AffineTarget
import FormalDP.PrivateStatistics.Risk.TargetPerturbation
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local

/-! # Differentiable targets: affine reduction and slow windows
Manuscript: `eq:target-efficiency-constant`, the affine reduction in the proof of
`thm:differentiable-target-local`. The nonlinear local minimax limit follows from slow-window remainder control
and the full target-perturbation comparison. Compact target efficiency is assembled in `Efficiency/Compact/Target`. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- The paper's budget condition admits slowly expanding windows on which the
weighted target remainder is uniformly negligible. Only a derivative at the center
is required (`thm:differentiable-target-local`). -/
theorem exists_slowWindow_target_remainder {p m : ℕ} {ψ : E p → E m} {a : E p}
    {B : E p →L[ℝ] E m} (hd : HasFDerivAt ψ B a) (W : E m →L[ℝ] E m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ)*Real.sqrt
        (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
        weightedNorm W (ψ (a+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u)
          -ψ a-Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • B u) ≤
        ε*Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) := by
  have hs := commonVarianceScale_tendsto_zero_of_budget ρ hρ hbudget
  simp only [mul_pow, Real.sq_sqrt (hρ _)] at hs
  have hσ := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simp only [Real.sqrt_zero] at hσ
  obtain ⟨R, hR, hr, he⟩ := HasFDerivAt.exists_slowWindow_remainder hd _
    (fun n => Real.sqrt_nonneg _) hσ
  refine ⟨R, hR, hr, ?_⟩
  intro ε hε
  have hc : 0 < Real.sqrt ‖W‖+1 := by positivity
  filter_upwards [he (ε/(Real.sqrt ‖W‖+1)) (div_pos hε hc)] with n hn
  intro u hu
  apply (weightedNorm_le_opNorm W _).trans
  apply (mul_le_mul_of_nonneg_left (hn u hu) (Real.sqrt_nonneg _)).trans
  have hb : Real.sqrt ‖W‖*(ε/(Real.sqrt ‖W‖+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hc).mpr
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb
    (Real.sqrt_nonneg (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)))

end FormalDP

namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {p m : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The local theorem transfers to every affine target, including rank-zero maps.
Since there is no nonlinear remainder, all admissible original windows are retained. -/
theorem affineTarget_local_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (B : E p →L[ℝ] E m) (c : E m) (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E p => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞)))
        (fun θ => c+B θ) n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight B W)) hβ)) := by
  simp_rw [privateMinimaxRisk_affine _ B hW c]
  exact M.unifiedLocal_minimax_tendsto θ₀ hC1 (pullbackWeight B W)
    (pullbackWeight_positiveSemidefinite B hW) hI R ρ hρ hR hbudget hradius hβ hshare

/-- A uniform first-order target remainder transfers the local minimax limit.
Unlike the affine theorem, the window is required to control the nonlinear remainder. -/
theorem differentiableTarget_local_minimax_of_remainder (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (ψ : E p → E m) (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
      weightedNorm W (ψ (θ₀.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u)
        -ψ θ₀.val-Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • B u) ≤
      ε*Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E p => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞)))
        ψ n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight B W)) hβ)) := by
  let σ := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
  have hsquare (n : ℕ) : (σ n)^2 = commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n) := by
    apply Real.sq_sqrt
    have := hρ n
    unfold commonVarianceScale
    positivity
  have hp : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply Real.sqrt_pos.mpr
    apply commonVarianceScale_pos (by exact_mod_cast hn)
    exact mul_pos (sq_pos_of_pos (by exact_mod_cast hn)) (hρ n)
  have hwin := affineParameterWindows_eventually_subset M.open_domain θ₀.val θ₀.property
    (fun n => (R n : ℝ)) σ (fun n => Real.sqrt_nonneg _) hradius
  have ht := M.affineTarget_local_minimax_tendsto θ₀ hC1 B (ψ θ₀.val-B θ₀.val) W hW
    hI R ρ hρ hR hbudget hradius hβ hshare
  have htransfer := privateMinimaxRisk_target_perturbation_tendsto
    (fun θ : E p => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞)))
    (fun _ θ => ψ θ₀.val-B θ₀.val+B θ) (fun _ θ => ψ θ) ρ σ
    (fun n => {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+σ n • u})
    (hwin.mono (by
      intro n hn θ hθ
      obtain ⟨u, hu, rfl⟩ := hθ
      exact M.probability ⟨_, hn u hu⟩)) hW hp ?_ (by simpa only [hsquare] using ht)
  · simpa only [hsquare] using htransfer
  · intro ε hε
    filter_upwards [hrem ε hε] with n hn
    rintro θ ⟨u, hu, rfl⟩
    have he : ψ θ₀.val-B θ₀.val+B (θ₀.val+σ n • u)-ψ (θ₀.val+σ n • u) =
        -(ψ (θ₀.val+σ n • u)-ψ θ₀.val-σ n • B u) := by
      rw [map_add, map_smul]
      abel
    rw [he]
    simpa only [weightedNorm, map_neg, inner_neg_neg] using hn u hu

/-- Local efficiency for a target differentiable only at the center, on a
sufficiently slow expanding window (`thm:differentiable-target-local`).
The target weight and its pullback may be singular, and the derivative may vanish. -/
theorem exists_differentiableTarget_local_minimax (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (ψ : E p → E m) (B : E p →L[ℝ] E m) (hd : HasFDerivAt ψ B θ₀.val)
    (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ)*Real.sqrt
        (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E p => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞)))
        ψ n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p (pullbackWeight B W)) hβ)) := by
  obtain ⟨R, hR, hr, hrem⟩ := exists_slowWindow_target_remainder hd W ρ
    (fun n => (hρ n).le) hbudget
  exact ⟨R, hR, hr, M.differentiableTarget_local_minimax_of_remainder θ₀ hC1 ψ B W hW
    hI R ρ hρ hR hbudget hr hrem hβ hshare⟩

end FormalDP.DQMDensityModel
end
