import FormalDP.Papers.PreciseEfficiency.Applications.StratifiedBinaryDP
import FormalDP.Papers.PreciseEfficiency.Applications.StratifiedBinarySampling

/-!
# Actual minimax efficiency of the stratified binary release

Source: `thm:stratified-binary-efficiency` and `eq:stratified-binary-global`.
The lower bound ranges over all raw-record-private estimators; the upper
bound uses the same globally defined projected signed-count release.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace FormalDP.StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

/-- The source's diagonal weighted loss is the actual minimax quadratic loss. -/
theorem iidQuadraticRisk_eq_loss {n : ℕ}
    (M : EstimatorKernel (StratifiedBinaryRecord m) n m)
    (w : Fin m → ℝ) (θ : StratifiedBinaryParameter m) :
    iidQuadraticRisk D.law stratifiedBinaryParameterVector M (coordinateWeightOperator w) θ =
      mechanismRisk M (iidLaw (D.law θ) n) (loss w θ) := by
  unfold iidQuadraticRisk quadraticRisk
  have he : quadraticLoss (coordinateWeightOperator w) (stratifiedBinaryParameterVector θ) =
      loss w θ := by
    funext z
    rw [quadraticLoss_coordinateWeightOperator]
    rfl
  rw [he]

/-- Assemble a verified lower bound with the same original global upper bound. -/
private theorem efficiency_on_sets_of_lower
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞) (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hlo : ENNReal.ofReal (D.efficiencyConstant κ lam w) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w) (T n)) atTop) :
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) := by
  have hprivacy (n : ℕ) := D.mechanism_isApproxDP κ hκ hκ1 (hε n) (hδ n) n
  have hupper := D.mechanism_normalizedMaxRisk_limsup_le κ hκ hκ1 w (fun i => (hw i).le)
    ε δ lam hε hδ hγ0 hτ hk
    hlam
  have hrisk : ∀ n, worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
      (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n) ≤
      ⨆ θ : StratifiedBinaryParameter m, mechanismRisk
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (iidLaw (D.law θ) n) (loss w θ) := by
    intro n
    apply iSup_le
    intro θ
    rw [D.iidQuadraticRisk_eq_loss]
    exact le_iSup (fun t : StratifiedBinaryParameter m => mechanismRisk
      (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (iidLaw (D.law t) n) (loss w t)) θ.val
  have hupperT := (limsup_le_limsup
    (Eventually.of_forall fun n => mul_le_mul_right (hrisk n)
      (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹)))
    (by isBoundedDefault) (by isBoundedDefault)).trans hupper
  have hm := Eventually.of_forall (f := atTop) fun n => mul_le_mul_right
    (approxDPMinimaxRisk_le D.law stratifiedBinaryParameterVector
      (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (hprivacy n) (coordinateWeightOperator w) (T n))
    (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹))
  exact ⟨hprivacy,
    tendsto_of_le_liminf_of_limsup_le hlo ((limsup_le_limsup hm).trans hupperT)
      (by isBoundedDefault) (by isBoundedDefault),
    tendsto_of_le_liminf_of_limsup_le (hlo.trans (liminf_le_liminf hm)) hupperT
      (by isBoundedDefault) (by isBoundedDefault)⟩

/-- Finite-regime equality on every set sequence containing the balanced local directions. -/
theorem finite_efficiency_on_sets
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) := by
  have hlam0 : 0 ≤ lam := ge_of_tendsto hlam
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hlo := D.minimax_finite_liminf w hw ε δ hε hδ hτ hlam hk T hT
  have hconstant := D.efficiencyConstant_finite κ lam hlam0 w
  simp only [samplingConstant, noiseCoefficient] at hconstant
  rw [← hconstant] at hlo
  exact D.efficiency_on_sets_of_lower κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ
    (ENNReal.ofReal lam) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlam) hk T hlo

/-- Global finite-regime minimax equality and attainment on the full closed
cube by the original center-free projected signed-count release. -/
theorem global_finite_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) := by
  apply D.finite_efficiency_on_sets κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ hlam hk (fun _ => Set.univ)
  intro h
  filter_upwards [localDirection_eventually_interior (stratifiedBinaryInteriorCenter m) ε δ hτ h]
    with n hn
  exact ⟨⟨_, hn⟩, rfl, Set.mem_univ _⟩

/-- At the balanced center, every diverging weighted L¹ window has the same
finite-regime value and is attained by the same original release. This in
particular retains every admissible shrinking window of the manuscript. -/
theorem local_finite_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let T := fun n => {θ : StratifiedBinaryParameter m | stratifiedBinaryParameterVector θ ∈
      (fun h => (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' {h | weightedCoordinateNorm D.weight h ≤ R n}}
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ (ENNReal.ofReal lam) w))) := by
  intro T
  apply D.finite_efficiency_on_sets κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ hlam hk T
  intro h
  filter_upwards [localDirection_eventually_interior (stratifiedBinaryInteriorCenter m) ε δ hτ h,
    hR.eventually_ge_atTop (weightedCoordinateNorm D.weight h)] with n hn hRn
  exact ⟨⟨_, hn⟩, rfl, h, hRn, rfl⟩

/-- Full-cube sampling minimax equality and attainment by the original release. -/
theorem global_sampling_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ ∞ w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ ∞ w))) := by
  apply D.efficiency_on_sets_of_lower κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ ∞
    (ENNReal.tendsto_ofReal_nhds_top.mpr hlam) hk (fun _ => Set.univ)
  simpa only [efficiencyConstant_infinite, samplingConstant] using
    D.global_minimax_sampling_liminf w hw ε δ hε hδ hτ hlam

/-- Sampling equality on every diverging original weighted window. -/
theorem local_sampling_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let T := fun n => {θ : StratifiedBinaryParameter m | stratifiedBinaryParameterVector θ ∈
      (fun h => (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' {h | weightedCoordinateNorm D.weight h ≤ R n}}
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ ∞ w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ ∞ w))) := by
  intro T
  apply D.efficiency_on_sets_of_lower κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ ∞
    (ENNReal.tendsto_ofReal_nhds_top.mpr hlam) hk T
  simpa only [efficiencyConstant_infinite, samplingConstant] using
    D.local_minimax_sampling_liminf w hw ε δ hε hδ hτ hlam R hR

/-- The original global efficiency theorem in all extended regimes, with the same release. -/
theorem global_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) := by
  by_cases htop : lam = ∞
  · subst lam
    exact D.global_sampling_efficiency κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ
      (ENNReal.tendsto_ofReal_nhds_top.mp hlam) hk
  · have hreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
        (ENNReal.tendsto_toReal htop).comp hlam
    simpa only [ENNReal.ofReal_toReal htop] using
      D.global_finite_efficiency κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ hreal hk

/-- The original local efficiency theorem in all extended regimes, with the same release. -/
theorem local_efficiency
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let T := fun n => {θ : StratifiedBinaryParameter m | stratifiedBinaryParameterVector θ ∈
      (fun h => (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' {h | weightedCoordinateNorm D.weight h ≤ R n}}
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ lam w))) := by
  by_cases htop : lam = ∞
  · subst lam
    exact D.local_sampling_efficiency κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ
      (ENNReal.tendsto_ofReal_nhds_top.mp hlam) hk R hR
  · have hreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
        (ENNReal.tendsto_toReal htop).comp hlam
    simpa only [ENNReal.ofReal_toReal htop] using
      D.local_finite_efficiency κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ hreal hk R hR

/-- At every interior center the original release attains the full private
minimax value vκ Σᵢwᵢ/πᵢ² on every diverging weighted L¹ window. -/
theorem local_privacy_efficiency
    (θ₀ : stratifiedBinaryDomain m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let T := fun n => {θ : StratifiedBinaryParameter m | stratifiedBinaryParameterVector θ ∈
      (fun h => θ₀.val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' {h | weightedCoordinateNorm D.weight h ≤ R n}}
    (∀ n, IsApproxDP (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
        (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ 0 w))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector
        (D.mechanism κ hκ hκ1 (ε n) (δ n) n) (coordinateWeightOperator w) (T n)) atTop
      (𝓝 (ENNReal.ofReal (D.efficiencyConstant κ 0 w))) := by
  intro T
  have hzero : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlam
  apply D.efficiency_on_sets_of_lower κ hκ hκ1 w hw ε δ hε hδ hγ0 hτ 0 hzero hk T
  simpa only [efficiencyConstant_zero, noiseCoefficient] using
    D.local_minimax_privacy_liminf θ₀ w hw ε δ hε hδ hτ hlam hk R hR

end FormalDP.StratifiedBinaryDesign
