import FormalDP.Statistics.Models.Categorical.Contrasts
import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import FormalDP.Papers.PreciseEfficiency.Applications.ScalarDP
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition

/-!
# Scalar contrasts in the categorical DP model

The categorical contrasts use `eq:categorical-functional-constant`
and `eq:categorical-linear-functional-release`
from the examples and their supplementary proofs.

The coefficient width is the minimum global sensitivity. The same empirical
coefficient release is independent of the local center, has exact unbiased
risk, and attains the privacy-regime full-mechanism minimax constant.
Interior categorical laws and the original half-L¹ score windows are retained;
constant coefficients have zero risk for all sample sizes and budgets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP
variable {d : ℕ}

def categoricalDPCentral (q₀ : CategoricalParameter d) :
    CentralL1DensityModel (Measure.count : Measure (Option (Fin d))) (openCategoricalSimplex d) :=
  (categoricalDQM d).toCentralL1 q₀

theorem categoricalDPCentral_law (q₀ q : CategoricalParameter d) :
    (categoricalDPCentral q₀).modelLaw q = categoricalLaw q := rfl

theorem categoricalDPCentral_identifiable (q₀ : CategoricalParameter d) :
    Function.Injective (dpAmbientScoreMap (categoricalDPCentral q₀).centerLaw
      (categoricalDPCentral q₀).score
      ((categoricalDPCentral q₀).score_integrable.integrable (by norm_num))
      (categoricalDPCentral q₀).score_centered) := by
  exact dpAmbientScoreMap_injective_of_fisher_pos (categoricalLaw q₀)
    (categoricalProbabilityScore q₀) ((operatorMatrix_posDef_iff _).mp (categoricalDQM_fisher_posDef q₀))

/-- `eq:categorical-functional-constant`: the full scalar DP sensitivity
is the global coefficient width, independent of the interior center. -/
theorem dpCategoricalContrast_sensitivity (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) :
    (categoricalDPCentral q₀).scalarDPSensitivity (categoricalContrastDerivative c) = scalarOscillation c := by
  obtain ⟨g, hg, hwidth⟩ := (categoricalDPCentral q₀).exists_scalarDP_minimum_sensitivity
    (categoricalDPCentral_identifiable q₀) (categoricalContrastDerivative c)
  have hmean : (∫ j, g j ∂categoricalLaw q₀) = 0 := hg.2.2.1
  have hcal (h : E d) : (∫ j, ⟪categoricalScoreVector q₀ j, h⟫ * g j ∂categoricalLaw q₀) =
      categoricalContrastDerivative c h := hg.2.2.2 h
  rw [categoricalContrast_centered_unique c g q₀ hmean hcal,
    categoricalContrast_centered_oscillation] at hwidth
  exact hwidth.symm

/-- The original coefficient empirical mean plus noise. The stored affine
normalization is independent of the unknown center and all probability laws. -/
def dpCategoricalContrastMechanism (c : Option (Fin d) → ℝ)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism (Option (Fin d)) (E 1) n :=
  dpFiniteBudgetAffineMeanMechanism
    (dpUnitScalarStatistic (categoricalContrastNormalized c) (measurable_of_finite _)
      (categoricalContrastNormalized_abs_le c))
    (scalarE1 (categoricalContrastMidpoint c)) (scalarOscillation c) n ε δ hε hδ

theorem dpCategoricalContrastMechanism_isApproxDP (c : Option (Fin d) → ℝ)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpCategoricalContrastMechanism c n ε δ hε hδ) ε δ :=
  dpFiniteBudgetAffineMeanMechanism_isApproxDP _ _ _ n hε hδ

/-- The same center-free coefficient release is the scalar optimal query
at every interior center, including all finite zero-budget prefixes. -/
theorem dpCategoricalContrastMechanism_eq_scalarQuery (c : Option (Fin d) → ℝ)
    (q₀ : CategoricalParameter d) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpCategoricalContrastMechanism c n ε δ hε hδ =
      (categoricalDPCentral q₀).scalarDPQueryMechanism (categoricalContrastDerivative c)
        (categoricalContrast c) (categoricalContrastNormalized c) (measurable_of_finite _)
        (categoricalContrastNormalized_abs_le c) n ε δ hε hδ := by
  unfold dpCategoricalContrastMechanism CentralL1DensityModel.scalarDPQueryMechanism
  rw [dpCategoricalContrast_sensitivity]
  have hmean := categoricalContrastNormalized_mean c q₀
  have he : categoricalContrast c (categoricalDPCentral q₀).center - scalarOscillation c *
      (∫ j, categoricalContrastNormalized c j ∂(categoricalDPCentral q₀).centerLaw) =
        categoricalContrastMidpoint c := by
    change categoricalContrast c q₀.val - scalarOscillation c *
      (∫ j, categoricalContrastNormalized c j ∂categoricalLaw q₀) = _
    linarith
  rw [he]

/-- The center cancels from the bias for every actual categorical law. -/
theorem dpCategoricalContrast_bias_zero (c : Option (Fin d) → ℝ)
    (q₀ q : CategoricalParameter d) :
    (categoricalDPCentral q₀).scalarDPQueryBias (categoricalContrastDerivative c)
      (categoricalContrast c) (categoricalContrastNormalized c) q.val = 0 := by
  unfold CentralL1DensityModel.scalarDPQueryBias
  rw [dpCategoricalContrast_sensitivity]
  change scalarOscillation c *
    ((∫ j, categoricalContrastNormalized c j ∂categoricalLaw q) -
      (∫ j, categoricalContrastNormalized c j ∂categoricalLaw q₀)) -
    (categoricalContrast c q.val - categoricalContrast c q₀.val) = 0
  linarith [categoricalContrastNormalized_mean c q, categoricalContrastNormalized_mean c q₀]

/-- The variance restored to target units is the coefficient variance. -/
theorem dpCategoricalContrast_variance_restore (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) :
    scalarOscillation c ^ 2 * variance (categoricalContrastNormalized c) (categoricalLaw q) =
      variance c (categoricalLaw q) := by
  have he : c = fun j => categoricalContrastMidpoint c +
      scalarOscillation c * categoricalContrastNormalized c j :=
    funext (fun j => (categoricalContrastNormalized_restore c j).symm)
  have hvar := congrArg (fun g => variance g (categoricalLaw q)) he
  rw [variance_const_add ((measurable_of_finite _).aestronglyMeasurable), variance_const_mul] at hvar
  exact hvar.symm

/-- Exact risk of the original coefficient release, including zero width. -/
theorem dpCategoricalContrastMechanism_squaredRisk (c : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpCategoricalContrastMechanism c n ε δ hε hδ) (iidLaw (categoricalLaw q) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (categoricalContrast c q.val))) =
      ENNReal.ofReal (variance c (categoricalLaw q) / n + scalarOscillation c ^ 2 *
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  have hr := (categoricalDPCentral q).scalarDPQueryMechanism_squaredRisk
    (categoricalContrastDerivative c) (categoricalContrast c) (categoricalContrastNormalized c)
    (measurable_of_finite _) (categoricalContrastNormalized_abs_le c) q hn hε hδ hγ
  rw [categoricalDPCentral_law, ← dpCategoricalContrastMechanism_eq_scalarQuery,
    dpCategoricalContrast_bias_zero, dpCategoricalContrast_sensitivity] at hr
  change mechanismRisk _ _ _ = ENNReal.ofReal (0 ^ 2 + scalarOscillation c ^ 2 *
    variance (categoricalContrastNormalized c) (categoricalLaw q) / n + _) at hr
  rw [dpCategoricalContrast_variance_restore] at hr
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hr

/-- `eq:categorical-linear-functional-release`: the actual output law is
coefficient empirical mean plus the manuscript noise in coefficient units. -/
theorem dpCategoricalContrastMechanism_release_law (c : Option (Fin d) → ℝ)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (S : Dataset (Option (Fin d)) n) :
    (dpCategoricalContrastMechanism c n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarE1 ((n : ℝ)⁻¹ * ∑ i, c (S i)) +
          (scalarOscillation c / dpTau n ε δ) • z) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (n : ℝ) * categoricalContrastMidpoint c +
      scalarOscillation c * (∑ i, categoricalContrastNormalized c (S i)) = ∑ i, c (S i) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => categoricalContrastNormalized_restore c (S i))
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] using h
  unfold dpCategoricalContrastMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, dpFiniteBudgetMeanMechanism_of_positive_scale _ hn hε hδ hγ,
    FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  fin_cases i
  simp [Function.comp_def, empiricalMean, dpUnitScalarStatistic,
    scalarE1, EuclideanSpace.basisFun_apply]
  rw [← hs]
  field_simp [hn0]
  ring

/-- The single center-free empirical coefficient release attains the exact
local full-mechanism minimax value `D_c² vκ` at every interior center. -/
theorem exists_dpCategoricalContrast_efficiency_window
    (c : Option (Fin d) → ℝ) (hc : ¬ ∀ j, c j = c none) (q₀ : CategoricalParameter d)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ R : ℕ → ℝ, (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (dpCategoricalContrastMechanism c n
        (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      (∀ n, (fun h => q₀.val + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h | ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ openCategoricalSimplex d) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk categoricalLaw (fun θ : CategoricalParameter d => scalarE1 (categoricalContrast c θ.val))
          (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          ((categoricalDPCentral q₀).scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (scalarOscillation c ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk categoricalLaw (fun θ : CategoricalParameter d => scalarE1 (categoricalContrast c θ.val)) n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          ((categoricalDPCentral q₀).scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (scalarOscillation c ^ 2 * scalarProfileMoment κ))) := by
  have ha : categoricalContrastDerivative c ≠ 0 := fun h =>
    hc ((categoricalContrastDerivative_eq_zero_iff c).mp h)
  have hcal (h : E d) :
      (∫ j, ⟪(categoricalDPCentral q₀).score j, h⟫ * categoricalContrastNormalized c j
        ∂(categoricalDPCentral q₀).centerLaw) =
        categoricalContrastDerivative c h /
          (categoricalDPCentral q₀).scalarDPSensitivity (categoricalContrastDerivative c) := by
    rw [dpCategoricalContrast_sensitivity]
    exact categoricalContrastNormalized_score_pairing c q₀ h
  have h := (categoricalDPCentral q₀).exists_scalarDPQuery_efficiency_window
    (categoricalDPCentral_identifiable q₀) (categoricalContrastDerivative c) ha
    (categoricalContrast c) (categoricalContrast_hasFDerivAt c q₀.val)
    (categoricalContrastNormalized c) (measurable_of_finite _) (categoricalContrastNormalized_abs_le c)
    hcal ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hlaw : (categoricalDPCentral q₀).modelLaw = categoricalLaw := funext (categoricalDPCentral_law q₀)
  have hcenter : (categoricalDPCentral q₀).center = q₀.val := rfl
  simpa only [← dpCategoricalContrastMechanism_eq_scalarQuery, dpCategoricalContrast_sensitivity,
    hlaw, hcenter] using h

/-- The same release is exactly the known constant when all coefficients
coincide, even at zero sample size or zero budget. -/
theorem dpCategoricalContrastMechanism_eq_constant (c : Option (Fin d) → ℝ)
    (hc : ∀ j, c j = c none) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpCategoricalContrastMechanism c n ε δ hε hδ =
      Mechanism.deterministic (fun _ => scalarE1 (c none)) measurable_const := by
  have hz := (categoricalContrast_oscillation_eq_zero_iff c).mpr hc
  have hm : categoricalContrastMidpoint c = c none := by
    simpa only [hz, zero_mul, add_zero] using categoricalContrastNormalized_restore c none
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  unfold dpCategoricalContrastMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, Mechanism.deterministic_apply]
  simp only [hz, zero_smul, add_zero, hm]
  simp

/-- A constant coefficient target has exactly zero risk at every finite budget. -/
theorem dpCategoricalContrastMechanism_risk_zero (c : Option (Fin d) → ℝ)
    (hc : ∀ j, c j = c none) (q : CategoricalParameter d)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    mechanismRisk (dpCategoricalContrastMechanism c n ε δ hε hδ) (iidLaw (categoricalLaw q) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (categoricalContrast c q.val))) = 0 := by
  have ht : categoricalContrast c q.val = c none := by
    rw [categoricalContrast_affine, (categoricalContrastDerivative_eq_zero_iff c).mpr hc]
    simp
  rw [dpCategoricalContrastMechanism_eq_constant c hc,
    mechanismRisk_deterministic _ _ _ _ (measurable_quadraticLoss _ _)]
  simp [ht, quadraticLoss]

/-- Zero-width targets have zero full-mechanism minimax risk on every set. -/
theorem dpCategoricalContrast_minimax_zero (c : Option (Fin d) → ℝ)
    (hc : ∀ j, c j = c none) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (T : Set (CategoricalParameter d)) :
    approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val)) n ε δ
      (ContinuousLinearMap.id ℝ (E 1)) T = 0 := by
  apply le_antisymm _ bot_le
  refine (approxDPMinimaxRisk_le categoricalLaw _ _
    (dpCategoricalContrastMechanism_isApproxDP c n hε hδ) _ T).trans ?_
  unfold worstCaseQuadraticRisk
  apply iSup_le
  intro q
  exact le_of_eq (dpCategoricalContrastMechanism_risk_zero c hc q.val n hε hδ)

/-- Actual half-L¹ score norm in the original zero-sum mass coordinates. -/
theorem categoricalDPCentral_score_norm (q₀ : CategoricalParameter d) (h : E d) :
    ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ =
      (|∑ i, h i| + ∑ i, |h i|) / 2 := by
  rw [CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
  change (∫ j, |⟪categoricalScoreVector q₀ j, h⟫| ∂categoricalLaw q₀) / 2 = _
  rw [categoricalLaw_integral]
  congr 1
  have hterm (j : Option (Fin d)) :
      categoricalWeight q₀.val j * |⟪categoricalScoreVector q₀ j, h⟫| =
        |categoricalWeightDerivative j h| := by
    rw [categoricalWeightDerivative_score, abs_mul, abs_of_pos (categoricalWeight_pos q₀ j)]
  simp [smul_eq_mul, hterm, Fintype.sum_option, categoricalWeightDerivative]

/-- Uniform coefficient variance bound, with no dependence on the center. -/
theorem dpCategoricalContrast_variance_le (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) :
    variance c (categoricalLaw q) ≤ scalarOscillation c ^ 2 / 4 := by
  rw [← dpCategoricalContrast_variance_restore]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
    (dpUnitScalarStatistic_variance_le (categoricalContrastNormalized c) (measurable_of_finite _)
      (categoricalContrastNormalized_abs_le c) (categoricalLaw q)) (sq_nonneg (scalarOscillation c))

/-- The same actual release has the source's population-uniform risk bound. -/
theorem dpCategoricalContrastMechanism_squaredRisk_le (c : Option (Fin d) → ℝ)
    (q : CategoricalParameter d) {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpCategoricalContrastMechanism c n ε δ hε hδ) (iidLaw (categoricalLaw q) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (categoricalContrast c q.val))) ≤
      ENNReal.ofReal (scalarOscillation c ^ 2 / (4 * n) + scalarOscillation c ^ 2 *
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  rw [dpCategoricalContrastMechanism_squaredRisk c q hn hε hδ hγ]
  apply ENNReal.ofReal_le_ofReal
  have h := div_le_div_of_nonneg_right (dpCategoricalContrast_variance_le c q) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  simpa only [div_div, add_comm] using add_le_add_right h
    (scalarOscillation c ^ 2 * (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2)

/-- The privacy-regime subset-probability constant is `vκ`. -/
theorem dpCategoricalContrast_indicator_constant (S : Finset (Option (Fin d)))
    (hS : S.Nonempty) (hSc : ∃ j, j ∉ S) (q₀ : CategoricalParameter d) (κ : ℝ) :
    (categoricalDPCentral q₀).scalarDPSensitivity
      (categoricalContrastDerivative (fun j => if j ∈ S then (1 : ℝ) else 0)) ^ 2 *
      scalarProfileMoment κ = scalarProfileMoment κ := by
  rw [dpCategoricalContrast_sensitivity, categoricalContrast_indicator_oscillation S hS hSc]
  ring

/-- The privacy-regime difference-of-probabilities constant is `4 vκ`. -/
theorem dpCategoricalContrast_difference_constant (i j : Option (Fin d)) (hij : i ≠ j)
    (q₀ : CategoricalParameter d) (κ : ℝ) :
    (categoricalDPCentral q₀).scalarDPSensitivity
      (categoricalContrastDerivative (fun k => (if k = i then (1 : ℝ) else 0) -
        (if k = j then 1 else 0))) ^ 2 * scalarProfileMoment κ = 4 * scalarProfileMoment κ := by
  rw [dpCategoricalContrast_sensitivity, categoricalContrast_difference_oscillation i j hij]
  ring

end FormalDP
