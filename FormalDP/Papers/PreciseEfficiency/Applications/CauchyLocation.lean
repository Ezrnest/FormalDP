import FormalDP.Statistics.Models.CauchyLocation
import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local

/-!
# Cauchy location efficiency

The Cauchy row of `tab:exact-constants`: the actual probability law and its
proved DQM/L¹-C¹ regularity yield the privacy constant π²γ²/2 and the local
minimax limit on every original admissible affine window.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP

/-- Exact information interval of the actual Cauchy score. -/
theorem cauchyLocation_diameterMatrixInformationRegion_iff (θ : ℝ) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) (J : Matrix (Fin 1) (Fin 1) ℝ) :
    J ∈ diameterMatrixInformationRegion (cauchyLocationScore θ γ hγ) ↔
      J 0 0 ∈ Set.Icc (0 : ℝ) ((1/(Real.pi*(γ : ℝ)))^2) := by
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [cauchyLocationScore_apply, cauchyLocationScoreValue_absMean θ hγ]
  ring_nf

/-- The exact privacy endpoint for every location and every positive scale. -/
theorem cauchyLocation_privateConstant (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    privateEfficiencyConstant (cauchyLocationScore θ γ hγ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = ENNReal.ofReal (Real.pi^2*(γ : ℝ)^2/2) := by
  have ha : 0 < 1/(Real.pi*(γ : ℝ)) := by positivity
  have he := scalar_privateConstant_of_absMean (cauchyLocationScore θ γ hγ) ha.ne' (by
    simp_rw [cauchyLocationScore_apply, cauchyLocationScoreValue_absMean θ hγ,
      abs_of_pos ha]
    ring)
  rw [he]
  congr 1
  field_simp

theorem cauchyLocation_unifiedConstant_zero (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    unifiedEfficiencyConstant (cauchyLocationScore θ γ hγ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (Real.pi^2*(γ : ℝ)^2/2) := by
  rw [unifiedEfficiencyConstant_zero, cauchyLocation_privateConstant θ hγ]

/-- Transport the constant between equal actual laws and equal score functions. -/
theorem cauchyLocationDQM_unifiedConstant (θ : Set.univ (α := E 1))
    {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) (W : Matrix (Fin 1) (Fin 1) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((cauchyLocationDQM γ hγ).score θ) W hβ =
      unifiedEfficiencyConstant (cauchyLocationScore (θ.val 0) γ hγ) W hβ := by
  have htransport {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (r : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : r.toFun = t.toFun) :
      unifiedEfficiencyConstant r W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : r = t := by
      cases r
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (cauchyLocationDQM_law θ hγ) (cauchyLocationDQM_score θ hγ)

theorem cauchyLocationDQM_privateConstant (θ : Set.univ (α := E 1))
    {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    privateEfficiencyConstant ((cauchyLocationDQM γ hγ).score θ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = ENNReal.ofReal (Real.pi^2*(γ : ℝ)^2/2) := by
  rw [← unifiedEfficiencyConstant_zero, cauchyLocationDQM_unifiedConstant,
    cauchyLocation_unifiedConstant_zero]

/-- Full local minimax equality, with the genuine variational constant and
all privacy shares; no Cauchy regularity is supplied by the caller. -/
theorem cauchyLocation_local_minimax_tendsto (θ₀ : E 1) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) (W : E 1 →L[ℝ] E 1) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => cauchyMeasure (θ 0) γ) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (cauchyLocationScore (θ₀ 0) γ hγ)
        (operatorMatrix 1 W) hβ)) := by
  have hh := (cauchyLocationDQM γ hγ).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (cauchyLocationDQM_densityL1_contDiff hγ).contDiffOn W hW
    (cauchyLocationDQM_fisher_posDef _ hγ) R ρ hρ hR hbudget hradius hβ hshare
  rw [cauchyLocationDQM_unifiedConstant] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((cauchyLocationDQM γ hγ).density θ x : ℝ≥0∞)) =
        cauchyMeasure (θ 0) γ := cauchyLocationDensity_law _ hγ
  simpa only [hlaw] using hh

/-- The table's numerical constant is the actual full-mechanism minimax
limit, on every diverging window with Rₙ/τₙ → 0. -/
theorem cauchyLocation_private_minimax_tendsto (θ₀ : E 1) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => cauchyMeasure (θ 0) γ) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (Real.pi^2*(γ : ℝ)^2/2))) := by
  have hh := (cauchyLocationDQM γ hγ).privateLocal_minimax_tendsto_of_C1
    ⟨θ₀, Set.mem_univ _⟩ (cauchyLocationDQM_densityL1_contDiff hγ).contDiffOn
    (ContinuousLinearMap.id ℝ (E 1)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (cauchyLocationDQM_fisher_posDef _ hγ) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid, cauchyLocationDQM_privateConstant] at hh
  have hlaw (θ : E 1) : volume.withDensity
      (fun x => ((cauchyLocationDQM γ hγ).density θ x : ℝ≥0∞)) =
        cauchyMeasure (θ 0) γ := cauchyLocationDensity_law _ hγ
  simpa only [hlaw] using hh

end FormalDP
