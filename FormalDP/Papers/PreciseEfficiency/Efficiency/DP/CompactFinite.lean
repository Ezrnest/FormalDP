import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.CompactFinite
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactAttainment

/-!
# Finite-regime compact finite-alphabet efficiency

The finite-λ part of `thm:compact-finite-alphabet-efficiency`, with both
`eq:compact-finite-relative-risk` and `eq:compact-finite-minimax-risk` and one
actual sequence attaining both limits. The full-direction constant is the
same count-profile variational value on both sides.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {d p m : ℕ} {κ lam : ℝ}

/-- Exact compact efficiency under finite λ, including λ=0. Both minimax
limits and both limits for the same original-budget private estimators hold.
The boundary is retained via `K = closure (interior K)`; all privacy-share
endpoints and finite zero-budget prefixes are allowed. -/
theorem exists_dpCompactFinite_efficiency
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U) (hregular : K = closure (interior K))
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ} (hM : 0 ≤ M)
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t ∈ K, ENNReal.ofReal (C t) =
      dpExpandingWindowValue κ (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    ∃ θmax ∈ K, (∀ θ ∈ K, C θ ≤ C θmax) ∧
      ∃ Est : (n : ℕ) → EstimatorKernel (Option (Fin d)) n m,
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        Tendsto (fun n => dpCompactRelativeMaxRisk (fun θ => categoricalLaw (q θ))
          ψ K C W n (ε n) (δ n) (Est n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (Est n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) ∧
        Tendsto (fun n => dpCompactRelativeMinimaxRisk (fun θ => categoricalLaw (q θ))
          ψ K C W n (ε n) (δ n)) atTop (𝓝 1) ∧
        Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W K)
          atTop (𝓝 (ENNReal.ofReal (C θmax))) := by
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hWpsd : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  obtain ⟨θmax, hmaxK, hmax, Est, hprivate, hrelUpper, habsUpper, hrelMinUpper, habsMinUpper⟩ :=
    exists_dpCompact_finite_limsup_upper q ψ hU hK hne hKU hq hψ Linv hinv hM hfull
      hκ0 hκ1 W hWpsd C hC hCpos (fun t ht => (hCeq t ht).ge)
      ε δ hε hδ hτ hshare hlambda
  have hqd (θ : E p) (hθ : θ ∈ K) :
      HasFDerivAt (fun t => (q t).val) (fderiv ℝ (fun t => (q t).val) θ) θ :=
    ((hq.contDiffAt (hU.mem_nhds (hKU hθ))).differentiableAt (by norm_num)).hasFDerivAt
  have hψd (θ : E p) (hθ : θ ∈ K) : HasFDerivAt ψ (fderiv ℝ ψ θ) θ :=
    ((hψ.contDiffAt (hU.mem_nhds (hKU hθ))).differentiableAt (by norm_num)).hasFDerivAt
  have habsLower := dpCompactFinite_minimax_lower_on_closure q ψ hregular hqd hψd W hW
    ε δ hε hδ hτ hlambda hshare C hC hCeq θmax hmaxK
  have hint : (interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hregular
    exact hne.ne_empty hregular
  obtain ⟨θ₀, hθ₀⟩ := hint
  have hrelLower := dpCompactFinite_relative_lower_at_interior q θ₀ _
    (hqd θ₀ (interior_subset hθ₀)) ψ _ (hψd θ₀ (interior_subset hθ₀)) W hW
    ε δ hε hδ hτ hlambda hshare hθ₀ C hCpos
    (hC θ₀ (interior_subset hθ₀)) (hCeq θ₀ (interior_subset hθ₀))
  have hrelCompare : ∀ n, dpCompactRelativeMinimaxRisk (fun θ => categoricalLaw (q θ))
      ψ K C W n (ε n) (δ n) ≤
      dpCompactRelativeMaxRisk (fun θ => categoricalLaw (q θ)) ψ K C W n (ε n) (δ n) (Est n) :=
    fun n => iInf_le_of_le ⟨Est n, hprivate n⟩ le_rfl
  have habsCompare : ∀ n,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W K ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (Est n) W K :=
    fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le (fun θ => categoricalLaw (q θ)) ψ (Est n) (hprivate n) W K) _
  refine ⟨θmax, hmaxK, hmax, Est, hprivate, ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_le_liminf_of_limsup_le
      (hrelLower.trans (liminf_le_liminf (Eventually.of_forall hrelCompare)
        (by isBoundedDefault) (by isBoundedDefault))) hrelUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le
      (habsLower.trans (liminf_le_liminf (Eventually.of_forall habsCompare)
        (by isBoundedDefault) (by isBoundedDefault))) habsUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hrelLower hrelMinUpper
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le habsLower habsMinUpper
      (by isBoundedDefault) (by isBoundedDefault)

end FormalDP
