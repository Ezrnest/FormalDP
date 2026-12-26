import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactLower
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CompactFinite
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingAttainment
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Compact finite-alphabet efficiency at the sampling endpoint

The λ = ∞ branch of `thm:compact-finite-alphabet-efficiency`.
The same actual original-budget estimator attains both compact criteria.
The lower bound uses the actual categorical submodel and its Fisher matrix,
not a supplied regular experiment or an assumed information identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {d p m : ℕ} {κ : ℝ}

/-- The effective covariance of the sampling readout is exactly the
sampling constant of the actual categorical submodel. -/
theorem dpCompactSamplingConstant_eq_allRegime
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (θ : U) {M : ℝ}
    (hfull : ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) θ.val h)‖)
    (κ : ℝ) (W : E m →L[ℝ] E m) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W *
      dpCompactModelSamplingCovariance q ψ θ.val θ.val)) =
      (categoricalSubmodelDQM q hU hq).allRegimeEfficiencyConstant
        θ κ ⊤ (fderiv ℝ ψ θ.val) W := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_top,
    categoricalSubmodelDQM_fisher, dpCompactModelSamplingCovariance_diagonal q ψ hfull]
  simp only [dpCompactEfficientInformation, dpCompactProbabilityDerivative, Matrix.mul_assoc]

/-- Exact relative and absolute compact minimax limits at λ = ∞, with one
actual sequence attaining both. Privacy-share endpoints, finite zero-budget
prefixes, boundary maximizers, and nonlinear targets are retained. -/
theorem exists_dpCompactSampling_efficiency
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U) (hregular : K = closure (interior K))
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ}
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (hCeq : ∀ t ∈ K, C t =
      Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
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
    exists_dpCompact_sampling_limsup_upper q ψ hU hK hne hKU hq hψ Linv hinv hfull
      hκ0 hκ1 W hWpsd C hC hCpos hCeq ε δ hε hδ hγ0 hτ hshare hlambda
  have hq1 : ContDiffOn ℝ 1 (fun t => (q t).val) U := hq.of_le (by norm_num)
  let N := categoricalSubmodelDQM q hU hq1
  have hI (θ : U) (hθ : θ.val ∈ K) : PositiveDefinite (fisherInformation (N.score θ)) :=
    categoricalSubmodelDQM_fisher_posDef q hU hq1 θ
      (dpCompactDerivative_injective_of_bound _ M (hfull θ.val hθ))
  have hψd (θ : U) (_hθ : θ.val ∈ K) : HasFDerivAt ψ (fderiv ℝ ψ θ.val) θ.val :=
    ((hψ.contDiffAt (hU.mem_nhds θ.property)).differentiableAt (by norm_num)).hasFDerivAt
  have hCU : ContinuousOn (fun θ : U => C θ.val) {θ : U | θ.val ∈ K} :=
    hC.comp continuous_subtypeVal.continuousOn (fun _ h => h)
  have hCe (θ : U) (hθ : θ.val ∈ K) : ENNReal.ofReal (C θ.val) =
      N.allRegimeEfficiencyConstant θ κ ⊤ (fderiv ℝ ψ θ.val) W := by
    rw [hCeq θ.val hθ]
    exact dpCompactSamplingConstant_eq_allRegime q ψ hU hq1 θ (hfull θ.val hθ) κ W
  have hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_nhds_top.mpr hlambda
  have hrelLower := N.dpCompactRelativeMinimax_lower hne hKU hregular hI ψ hψd W hW
    ε δ hε hδ hγ0 hτ ⊤ hlam hshare (fun θ : U => C θ.val)
    (fun θ hθ => hCpos θ.val hθ) hCU hCe
  change 1 ≤ liminf (fun n => dpCompactRelativeMinimaxRisk
    (fun θ : U => categoricalLaw (q θ.val)) (fun θ : U => ψ θ.val)
    {θ : U | θ.val ∈ K} (fun θ : U => C θ.val) W n (ε n) (δ n)) atTop at hrelLower
  simp_rw [dpCompactRelativeMinimaxRisk_subtype
    (fun θ => categoricalLaw (q θ)) ψ C (hK := hKU)] at hrelLower
  obtain ⟨θlow, hlowK, hlowmax, habsLower⟩ := N.exists_dpCompactMinimax_lower_max
    hK hne hKU hregular hI ψ hψd W hW ε δ hε hδ hγ0 hτ ⊤ hlam hshare
    (fun θ : U => C θ.val) hCU hCe
  have hmaxeq : C θlow.val = C θmax := le_antisymm (hmax θlow.val hlowK)
    (hlowmax ⟨θmax, hKU hmaxK⟩ hmaxK)
  change ENNReal.ofReal (C θlow.val) ≤ liminf (fun n =>
    ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ : U => categoricalLaw (q θ.val)) (fun θ : U => ψ θ.val)
        n (ε n) (δ n) W {θ : U | θ.val ∈ K}) atTop at habsLower
  simp_rw [hmaxeq, approxDPMinimaxRisk_subtype
    (fun θ => categoricalLaw (q θ)) ψ (hK := hKU)] at habsLower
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

/-- `thm:compact-finite-alphabet-efficiency` for every extended regime
λ ∈ [0,∞]. The finite branch is the original all-direction count-profile
value and the infinite branch is the actual efficient sampling covariance.
Both compact minimax criteria and the same attaining sequence are returned. -/
theorem exists_dpCompactFiniteAlphabet_efficiency
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ U) (hregular : K = closure (interior K))
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (Linv : ℝ≥0)
    (hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ Linv * dist (q θ).val (q t).val)
    {M : ℝ}
    (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hCpos : ∀ t ∈ K, 0 < C t)
    (lam : ℝ≥0∞)
    (hCeq : ∀ t ∈ K, ENNReal.ofReal (C t) =
      if lam = ⊤ then
        ENNReal.ofReal (Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t))
      else dpExpandingWindowValue κ
        (dpCompactCountInput q (fderiv ℝ (fun t => (q t).val)) lam.toReal t)
        (fun h => quadraticLoss W (fderiv ℝ ψ t h)) univ)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n)))
      atTop (𝓝 lam)) :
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
  by_cases htop : lam = ⊤
  · subst lam
    have hCe (t : E p) (ht : t ∈ K) : C t =
        Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t) := by
      have he := hCeq t ht
      simp only [ite_true] at he
      have hp : 0 < ENNReal.ofReal
          (Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t t)) := by
        rw [← he]
        exact ENNReal.ofReal_pos.mpr (hCpos t ht)
      simpa only [ENNReal.toReal_ofReal (hCpos t ht).le,
        ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hp).le] using congrArg ENNReal.toReal he
    exact exists_dpCompactSampling_efficiency q ψ hU hK hne hKU hregular hq hψ
      Linv hinv hfull W hW C hC hCpos hCe ε δ hε hδ hγ0 hτ hshare
      (ENNReal.tendsto_ofReal_nhds_top.mp hlambda)
  · have hlreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
        (ENNReal.tendsto_toReal htop).comp hlambda
    have hCe (t : E p) (ht : t ∈ K) := hCeq t ht
    simp only [ite_eq_right htop] at hCe
    have hfull' (t : E p) (ht : t ∈ K) (h : E p) :
        ‖h‖ ≤ |M| * ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖ :=
      (hfull t ht h).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))
    exact exists_dpCompactFinite_efficiency q ψ hU hK hne hKU hregular
      (hq.of_le (by norm_num)) (hψ.of_le (by norm_num)) Linv hinv (abs_nonneg M)
      hfull' W hW C hC hCpos hCe ε δ hε hδ hτ hshare hlreal

end FormalDP
