import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Statistics.Decision.ProjectionRisk
import FormalDP.Probability.GaussianProjections
import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.EuclideanLoss
import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.Papers.PreciseEfficiency.Efficiency.Attainment

/-!
# Papers / PreciseEfficiency / Applications / Categorical / Efficiency

Projected Gaussian estimators attain the global risk bound on the closed categorical simplex.
-/

section

/-! One actual Gaussian estimator over the entire closed categorical simplex.
The baseline-coordinate loss equals squared error of all category probabilities.
The raw affine estimator has exact finite-sample risk; its full-probability
projection and global efficiency are established below. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Matrix
namespace FormalDP
variable {d : ℕ}

/-- A regular-simplex configuration with an invertible nonbaseline mean map. -/
structure CategoricalGaussianConfiguration (d : ℕ) where
  equiv : E d ≃L[ℝ] E d
  diameter : DiameterLE (fun a => equiv (categoricalIndicatorVector a)) 1
  gram_eq : (operatorMatrix d (equiv : E d →L[ℝ] E d)).transpose *
    operatorMatrix d (equiv : E d →L[ℝ] E d) = categoricalSimplexGram d

/-- The configuration is constructed from the proved Gram realization theorem. -/
theorem categoricalGaussianConfiguration_exists (d : ℕ) :
    Nonempty (CategoricalGaussianConfiguration d) := by
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_statistic (categoricalSimplexGram_mem d)
  let U := categoricalConfigurationMap Φ.toFun
  have hg : (operatorMatrix d U).transpose * operatorMatrix d U = categoricalSimplexGram d := by
    have hh := hΦ (categoricalUniformParameter d)
    rw [categoricalStatistic_scoreMatrix] at hh
    exact hh
  have hd : (operatorMatrix d U).det ≠ 0 := by
    have hh := (categoricalSimplexGram_posDef d).det_pos.ne'
    rw [← hg, Matrix.det_mul, Matrix.det_transpose] at hh
    exact (mul_ne_zero_iff.mp hh).1
  obtain ⟨e, he⟩ := exists_equiv_of_operatorMatrix_det_ne_zero U hd
  refine ⟨⟨e, ?_, ?_⟩⟩
  · change DiameterLE (fun a => (e : E d →L[ℝ] E d) (categoricalIndicatorVector a)) 1
    rw [he]
    exact categoricalConfigurationMap_diameter Φ
  · simpa only [he] using hg

/-- Fix the configuration once, before the sample size, budget and parameter. -/
def categoricalGaussianConfiguration (d : ℕ) : CategoricalGaussianConfiguration d :=
  Classical.choice (categoricalGaussianConfiguration_exists d)

namespace CategoricalGaussianConfiguration
variable (C : CategoricalGaussianConfiguration d)

def statistic : UnitDiameterStatistic (Option (Fin d)) (E d) :=
  categoricalLinearStatistic (C.equiv : E d →L[ℝ] E d) C.diameter

/-- Release the same bounded statistic and apply its global linear inverse. -/
def estimator (n : ℕ) (ρ : ℝ) : EstimatorKernel (Option (Fin d)) n d :=
  (gaussianEmpiricalMean C.statistic n ρ).postprocess C.equiv.symm C.equiv.symm.continuous.measurable

theorem estimator_isZCDP (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsZCDP (C.estimator n ρ) ρ :=
  gaussianEmpiricalMean_postprocess_isZCDP C.statistic n ρ hρ _ _

/-- The exact finite-sample risk is valid at every face and vertex. -/
theorem estimator_risk (q : ClosedCategoricalParameter d) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    iidQuadraticRisk closedCategoricalLaw Subtype.val (C.estimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) q =
      ENNReal.ofReal ((1 - ∑ a, (categoricalWeight q.val a)^2) / n + (d : ℝ) / ((n : ℝ)^2 * ρ)) := by
  let A := operatorMatrix d (C.equiv : E d →L[ℝ] E d)
  have hA : A.det ≠ 0 := by
    have h := (categoricalSimplexGram_posDef d).det_pos.ne'
    rw [← C.gram_eq, Matrix.det_mul, Matrix.det_transpose] at h
    exact (mul_ne_zero_iff.mp h).1
  have hl := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hr : A.transpose * A⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
  have hW : PositiveSemidefinite ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    simpa using (categoricalFullProbabilityWeight_posDef d).posSemidef
  change quadraticRisk _ _ _ _ = _
  rw [estimator, linearGaussian_quadraticRisk_eq (P := closedCategoricalLaw q) C.statistic C.equiv hn ρ _ hW q.val
    (closedCategoricalLinearStatistic_mean (C.equiv : E d →L[ℝ] E d) C.diameter q),
    (operatorMatrix d).apply_symm_apply, operatorMatrix_equiv_symm]
  have hc : statisticCovarianceMatrix C.statistic (closedCategoricalLaw q) =
      A * categoricalCovariance q.val * A.transpose :=
    by
      have hh := closedCategoricalLinearStatistic_covariance (C.equiv : E d →L[ℝ] E d) C.diameter q
      exact hh
  rw [hc]
  change ENNReal.ofReal (Matrix.trace (categoricalFullProbabilityWeight d *
    (A⁻¹ * ((n : ℝ)⁻¹ • (A * categoricalCovariance q.val * A.transpose) +
      (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ) • 1) * A⁻¹.transpose))) = _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hρ.le]
  have hv : A⁻¹ * ((n : ℝ)⁻¹ • (A * categoricalCovariance q.val * A.transpose) +
      (1 / (2 * ((n : ℝ)^2 * ρ))) • 1) * A⁻¹.transpose =
      (n : ℝ)⁻¹ • categoricalCovariance q.val +
        (1 / (2 * ((n : ℝ)^2 * ρ))) • (categoricalSimplexGram d)⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc A (categoricalCovariance q.val) A.transpose,
      ← Matrix.mul_assoc A⁻¹ A, hl, Matrix.one_mul,
      Matrix.mul_assoc (categoricalCovariance q.val) A.transpose, hr, Matrix.mul_one]
    rw [← C.gram_eq, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hv, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  change ENNReal.ofReal ((n : ℝ)⁻¹ * Matrix.trace (categoricalFullProbabilityWeight d * categoricalCovariance q.val) +
    (1 / (2 * ((n : ℝ)^2 * ρ))) * finiteInverseLoss (categoricalFullProbabilityWeight d) (categoricalSimplexGram d)) = _
  rw [categoricalFullProbabilityWeight_trace, categoricalSimplexGram_loss]
  congr 1
  field_simp

/-- The same estimator has a sharp, attained maximum risk over the closed simplex. -/
theorem estimator_worstRisk {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.estimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ =
      ENNReal.ofReal (((d : ℝ) / (d + 1)) / n + (d : ℝ) / ((n : ℝ)^2 * ρ)) := by
  apply le_antisymm
  · apply iSup_le
    intro q
    rw [C.estimator_risk q.val hn hρ]
    apply ENNReal.ofReal_le_ofReal
    have hh := div_le_div_of_nonneg_right
      (categoricalFullProbability_sampling_le q.val.val) (show 0 ≤ (n : ℝ) by positivity)
    linarith
  · have hh := le_worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.estimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ
      (CategoricalParameter.toClosed (categoricalUniformParameter d)) (Set.mem_univ _)
    rw [C.estimator_risk _ hn hρ] at hh
    simpa only [CategoricalParameter.toClosed, categoricalUniformParameter_sampling] using hh

end CategoricalGaussianConfiguration

/-- Finite-sample global minimax upper bound from an actual globally private kernel. -/
theorem closedCategorical_minimax_le {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    privateMinimaxRisk closedCategoricalLaw Subtype.val n ρ
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ ≤
      ENNReal.ofReal (((d : ℝ) / (d + 1)) / n + (d : ℝ) / ((n : ℝ)^2 * ρ)) := by
  have hh := privateMinimaxRisk_le closedCategoricalLaw Subtype.val
    ((categoricalGaussianConfiguration d).estimator n ρ)
    ((categoricalGaussianConfiguration d).estimator_isZCDP n hρ)
    ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ
  rwa [(categoricalGaussianConfiguration d).estimator_worstRisk hn hρ] at hh

end FormalDP
end

end

section

/-! Global closed-simplex efficiency in the finite positive transition regime.
Manuscript: `eq:trans-categorical-global-constant`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {d : ℕ}

/-- A local interior window is a valid comparison experiment for the global
closed simplex, without changing the private estimator class. -/
theorem closedCategorical_local_minimax_le (n : ℕ) (ρ : ℝ)
    (W : E d →L[ℝ] E d) {T : Set (E d)} (hT : T ⊆ openCategoricalSimplex d) :
    privateMinimaxRisk (fun θ => Measure.count.withDensity
      (fun a => (categoricalDQM d).density θ a)) id n ρ W T ≤
      privateMinimaxRisk closedCategoricalLaw Subtype.val n ρ W Set.univ := by
  apply iInf_mono
  intro K
  apply iSup_le
  intro q
  let qc : ClosedCategoricalParameter d :=
    CategoricalParameter.toClosed ⟨q.val, hT q.property⟩
  exact le_worstCaseQuadraticRisk closedCategoricalLaw Subtype.val K.val W Set.univ qc (Set.mem_univ _)

/-- The matching global lower bound comes from the uniform interior law. The
radius is chosen from the budget, so no extra window assumption is required. -/
theorem closedCategorical_global_lower (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        privateMinimaxRisk closedCategoricalLaw Subtype.val n (ρ n)
          ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop := by
  let β := lam / (1 + lam)
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · dsimp [β]; apply (div_le_one (by positivity)).mpr; linarith
  have hs := finiteTransition_scales ρ hρ hlam hnρ (β := β) rfl
  let R : ℕ → ℝ≥0 := fun n => ⟨Real.sqrt (privacyLocalRate n (ρ n)), Real.sqrt_nonneg _⟩
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hs.1
  have hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0) := by
    change Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n)) / privacyLocalRate n (ρ n)) atTop (𝓝 0)
    simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp (show Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n))) atTop atTop from hR)
  let q := categoricalUniformParameter d
  let W := (operatorMatrix d).symm (categoricalFullProbabilityWeight d)
  have hW : PositiveSemidefinite W := by
    apply (operatorMatrix_posSemidef_iff _).mp
    simpa [W] using (categoricalFullProbabilityWeight_posDef d).posSemidef
  have ht := (categoricalDQM d).transitionLocal_minimax_tendsto q
    (categoricalDQM_densityL1_contDiff 1) W hW (categoricalDQM_fisher_posDef q)
    R ρ hρ hR hlocal hlam hnρ hβ rfl
  have he : ENNReal.ofReal β⁻¹ *
      unifiedEfficiencyConstant ((categoricalDQM d).score q) (operatorMatrix d W) hβ =
        ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam) := by
    change ENNReal.ofReal β⁻¹ * unifiedEfficiencyConstant (categoricalProbabilityScore q)
      (operatorMatrix d W) hβ = _
    rw [show operatorMatrix d W = categoricalFullProbabilityWeight d from (operatorMatrix d).apply_symm_apply _]
    rw [categoricalFullProbability_unified_constant, ← ENNReal.ofReal_mul (by positivity),
      categoricalUniformParameter_sampling]
    congr 1
    dsimp [β]
    field_simp
    ring
  rw [he] at ht
  rw [← ht.liminf_eq]
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  have hτ : ∀ᶠ n in atTop, privacyPriorRate n (ρ n) ≠ 0 := by
    filter_upwards [hs.1.eventually_gt_atTop 0] with n hn
    have hh : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
    exact_mod_cast hh
  filter_upwards [localParameterWindow_eventually_subset (openCategoricalSimplex_isOpen d)
    q.val q.property R (fun n => privacyPriorRate n (ρ n)) hτ hlocal] with n hn
  exact mul_le_mul_right (closedCategorical_local_minimax_le n (ρ n) W hn) _

/-- The exact normalized finite-sample upper bound has the claimed global limit. -/
theorem closedCategorical_riskBound_tendsto (ρ : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      ENNReal.ofReal (((d : ℝ) / (d + 1)) / n + d / ((n : ℝ)^2 * ρ n))) atTop
      (𝓝 (ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam))) := by
  have ht := ENNReal.continuous_ofReal.tendsto _ |>.comp
    (((tendsto_const_nhds (x := (d : ℝ))).div hnρ hlam.ne').const_add ((d : ℝ) / (d + 1)))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal ((d : ℝ) / (d + 1) + d / ((n : ℝ) * ρ n)) =
    ENNReal.ofReal ((n : ℝ) * (((d : ℝ) / (d + 1)) / n + d / ((n : ℝ)^2 * ρ n)))
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Global minimax efficiency on all faces of the closed simplex, including d=0.
Only the finite positive limit of n*rho is assumed; budgets may vanish on an
initial finite prefix. -/
theorem closedCategorical_global_minimax_tendsto (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk closedCategoricalLaw Subtype.val n (ρ n)
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam))) := by
  apply tendsto_of_le_liminf_of_limsup_le (closedCategorical_global_lower ρ hρ hlam hnρ)
  have ht := closedCategorical_riskBound_tendsto (d := d) ρ hlam hnρ
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hnρ hn
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro he; rw [← he, mul_zero] at hnρ; exact lt_irrefl _ hnρ)
  exact mul_le_mul_right (closedCategorical_minimax_le hn hp) _

/-- The one fixed regular-simplex Gaussian configuration attains the global
constant. It is chosen before n, rho, and q, with no data-dependent tuning. -/
theorem CategoricalGaussianConfiguration.global_risk_tendsto
    (C : CategoricalGaussianConfiguration d) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.estimator n (ρ n))
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam))) := by
  apply (closedCategorical_riskBound_tendsto ρ hlam hnρ).congr'
  filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hnρ hn
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro he; rw [← he, mul_zero] at hnρ; exact lt_irrefl _ hnρ)
  rw [C.estimator_worstRisk hn hp]

/-- An everywhere-private attaining sequence, even if some initial budgets are
zero. Only those terms use a constant estimator; eventually the same fixed
Gaussian configuration is used at every sample size. -/
theorem closedCategorical_exists_global_attainment (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∃ K : (n : ℕ) → EstimatorKernel (Option (Fin d)) n d,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ᶠ n in atTop, K n = (categoricalGaussianConfiguration d).estimator n (ρ n)) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (K n)
          ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop
        (𝓝 (ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam))) := by
  let C := categoricalGaussianConfiguration d
  let K : (n : ℕ) → EstimatorKernel (Option (Fin d)) n d := fun n =>
    if 0 < ρ n then C.estimator n (ρ n) else
      Mechanism.deterministic (fun _ : Dataset (Option (Fin d)) n => (0 : E d)) measurable_const
  have he : ∀ᶠ n in atTop, K n = C.estimator n (ρ n) := by
    filter_upwards [hnρ.eventually (lt_mem_nhds hlam)] with n hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hn; exact lt_irrefl _ hn)
    simp only [K, ite_eq_left hp]
  refine ⟨K, ?_, he, ?_⟩
  · intro n
    by_cases hp : 0 < ρ n
    · simpa only [K, ite_eq_left hp] using C.estimator_isZCDP n hp
    · simpa only [K, ite_eq_right hp] using
        (isZCDP_constant_estimator (X := Option (Fin d)) n (0 : E d) (ρ n) (hρ n))
  · apply (C.global_risk_tendsto ρ hρ hlam hnρ).congr'
    filter_upwards [he] with n hn
    rw [hn]

/-- The global closed categorical model has the matching strong-privacy lower
constant d, obtained from the uniform interior local model. -/
theorem closedCategorical_global_private_lower (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    (d : ℝ≥0∞) ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk closedCategoricalLaw Subtype.val n (ρ n)
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop := by
  have htau := privacyLocalRate_tendsto_atTop_of_budget ρ hρ hbudget
  let R : ℕ → ℝ≥0 := fun n => ⟨Real.sqrt (privacyLocalRate n (ρ n)), Real.sqrt_nonneg _⟩
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp htau
  have hr : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0) := by
    change Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n)) / privacyLocalRate n (ρ n)) atTop (𝓝 0)
    simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n))) atTop atTop from hR)
  let q := categoricalUniformParameter d
  let W := (operatorMatrix d).symm (categoricalFullProbabilityWeight d)
  have hW : PositiveSemidefinite W := by
    apply (operatorMatrix_posSemidef_iff _).mp
    simpa [W] using (categoricalFullProbabilityWeight_posDef d).posSemidef
  have hl := (categoricalDQM d).privateLocal_minimax_lower_of_C1 q
    (categoricalDQM_densityL1_contDiff 1) W hW R ρ hρ hR
    (privacyBudget_tendsto_zero ρ hρ hnρ) htau hr
  have hc : privateEfficiencyConstant ((categoricalDQM d).score q) (operatorMatrix d W) = (d : ℝ≥0∞) := by
    change privateEfficiencyConstant (categoricalProbabilityScore q) (operatorMatrix d W) = _
    rw [show operatorMatrix d W = categoricalFullProbabilityWeight d from (operatorMatrix d).apply_symm_apply _]
    rw [← unifiedEfficiencyConstant_zero, categoricalFullProbability_privacy_constant]
  rw [hc] at hl
  apply hl.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  have hτ : ∀ᶠ n in atTop, privacyPriorRate n (ρ n) ≠ 0 := by
    filter_upwards [htau.eventually_gt_atTop 0] with n hn
    have hh : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
    exact_mod_cast hh
  filter_upwards [localParameterWindow_eventually_subset (openCategoricalSimplex_isOpen d)
    q.val q.property R (fun n => privacyPriorRate n (ρ n)) hτ hr] with n hn
  rw [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
  exact mul_le_mul_right (closedCategorical_local_minimax_le n (ρ n) W hn) _

/-- Strong-privacy limit of the same finite global risk bound. -/
theorem closedCategorical_private_riskBound_tendsto (ρ : ℕ → ℝ)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      ENNReal.ofReal (((d : ℝ) / (d + 1)) / n + d / ((n : ℝ)^2 * ρ n))) atTop (𝓝 (d : ℝ≥0∞)) := by
  have ht : Tendsto (fun n : ℕ => (d : ℝ) / (d + 1) * ((n : ℝ) * ρ n) + d) atTop (𝓝 (d : ℝ)) := by
    simpa only [mul_zero, zero_add] using (hnρ.const_mul ((d : ℝ) / (d + 1))).add_const (d : ℝ)
  have hh := ENNReal.continuous_ofReal.tendsto _ |>.comp ht
  rw [ENNReal.ofReal_natCast] at hh
  apply hh.congr'
  filter_upwards [hbudget.eventually_gt_atTop 0] with n hb
  rw [← ENNReal.ofReal_mul hb.le]
  apply congrArg ENNReal.ofReal
  have hn0 : (n : ℝ) ≠ 0 := by intro h; simp [h] at hb
  have hρ0 : ρ n ≠ 0 := by intro h; simp [h] at hb
  dsimp only [Function.comp_def]
  field_simp

/-- The closed-simplex global efficiency also holds at the strong-privacy endpoint. -/
theorem closedCategorical_global_private_minimax_tendsto (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk closedCategoricalLaw Subtype.val n (ρ n)
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) Set.univ) atTop (𝓝 (d : ℝ≥0∞)) := by
  apply tendsto_of_le_liminf_of_limsup_le (closedCategorical_global_private_lower ρ hρ hnρ hbudget)
  rw [← (closedCategorical_private_riskBound_tendsto (d := d) ρ hnρ hbudget).limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hbudget.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
  exact mul_le_mul_right (closedCategorical_minimax_le hn hp) _

end FormalDP
end

end

section

/-! Local efficiency and actual Gaussian attainment for the saturated categorical
family. All model regularity and Fisher assumptions are discharged here.
The constant is variational for general β; its sampling endpoint is explicit.
Manuscript: `prop:categorical-prob`, `thm:local-minimax`, `thm:gauss-attain-limit`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {d : ℕ}

/-- The original affine local window, restricted to actual interior probability vectors. -/
def categoricalLocalWindow (q : CategoricalParameter d) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (n : ℕ) : Set (CategoricalParameter d) :=
  {θ | ∃ u : E d, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = q.val +
    Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}

section Local
variable (q : CategoricalParameter d) (W : E d →L[ℝ] E d)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))

include hρ hR hbudget hradius hshare in
/-- Exact local minimax efficiency under the actual categorical laws, with no
external DQM, L¹-C¹ or Fisher hypothesis. Covers every PSD loss and both endpoints. -/
theorem categoricalLocal_minimax_tendsto (hW : PositiveSemidefinite W) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n) W
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (unifiedEfficiencyConstant ((categoricalDQM d).score q) (operatorMatrix d W) hβ)) := by
  have ht := (categoricalDQM d).unifiedLocal_minimax_tendsto q
    (categoricalDQM_densityL1_contDiff 1) W hW (categoricalDQM_fisher_posDef q)
    R ρ hρ hR hbudget hradius hβ hshare
  apply ht.congr'
  filter_upwards [affineParameterWindows_eventually_subset (openCategoricalSimplex_isOpen d)
    q.val q.property (fun n => (R n : ℝ))
    (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun _ => Real.sqrt_nonneg _) hradius] with n hn
  congr 1
  symm
  exact privateMinimaxRisk_subtype
    (fun θ : E d => Measure.count.withDensity fun x => (categoricalDQM d).density θ x)
    id n (ρ n) W (U := openCategoricalSimplex d)
    (T := {θ | ∃ u : E d, ‖u‖ ≤ (R n : ℝ) ∧ θ = q.val +
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u})
    (by rintro θ ⟨u, hu, rfl⟩; exact hn u hu)

include hρ hR hbudget hradius hshare in
/-- The same actual private sequence attains the categorical efficiency constant
and its canonical Gaussian law, uniformly over the local window. -/
theorem categoricalLocal_exists_gaussian_attainment (hW : (operatorMatrix d W).PosDef) :
    ∃ K : (n : ℕ) → EstimatorKernel (Option (Fin d)) n d,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic (Option (Fin d)) (E d)) (F : E d → E d) (hF : Measurable F),
        (categoricalDQM d).IsStatisticMeanInverse q Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hF) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        worstCaseQuadraticRisk categoricalLaw Subtype.val (K n) W
          (categoricalLocalWindow q R ρ n)) atTop
        (𝓝 (unifiedEfficiencyConstant ((categoricalDQM d).score q) (operatorMatrix d W) hβ)) ∧
      Tendsto (fun n => ⨆ θ : categoricalLocalWindow q R ρ n,
        boundedLipschitzDist
          (normalizedEstimatorLaw (K n) (categoricalLaw θ.val) θ.val.val
            (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
          (matrixGaussianLaw
            (optimalUnifiedInformation ((categoricalDQM d).score q) hW hβ
              (categoricalDQM_fisher_posDef q))⁻¹
            (optimalUnifiedInformation_posDef ((categoricalDQM d).score q) hW hβ
              (categoricalDQM_fisher_posDef q)).inv.posSemidef)) atTop (𝓝 0) := by
  obtain ⟨K, hp, hrep, hrisk, hdist⟩ := (categoricalDQM d).exists_optimalGaussian_attaining_sequence
    q (categoricalDQM_densityL1_contDiff 1) W hW (categoricalDQM_fisher_posDef q)
    R ρ hρ hR hbudget hradius hβ hshare
  refine ⟨K, hp, hrep, ?_, hdist⟩
  apply hrisk.congr'
  filter_upwards [affineParameterWindows_eventually_subset (openCategoricalSimplex_isOpen d)
    q.val q.property (fun n => (R n : ℝ))
    (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun _ => Real.sqrt_nonneg _) hradius] with n hn
  congr 1
  symm
  exact worstCaseQuadraticRisk_subtype
    (fun θ : E d => Measure.count.withDensity fun x => (categoricalDQM d).density θ x)
    id (K n) W (U := openCategoricalSimplex d)
    (T := {θ | ∃ u : E d, ‖u‖ ≤ (R n : ℝ) ∧ θ = q.val +
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u})
    (by rintro θ ⟨u, hu, rfl⟩; exact hn u hu)

include hρ hR hbudget hradius in
/-- The sampling-dominated n-normalized local minimax risk has explicit limit
Tr(W (diag(q)-q qᵀ)), on the same affine windows and actual categorical laws. -/
theorem categoricalSampling_minimax_tendsto (hW : PositiveSemidefinite W)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n) W
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (ENNReal.ofReal (Matrix.trace (operatorMatrix d W * categoricalCovariance q.val)))) := by
  have ht := (categoricalDQM d).samplingLocal_minimax_tendsto q
    (categoricalDQM_densityL1_contDiff 1) W hW (categoricalDQM_fisher_posDef q)
    R ρ hρ hR hbudget hradius hnρ
  rw [finiteInverseLoss, categoricalDQM_fisher_inv] at ht
  apply ht.congr'
  filter_upwards [affineParameterWindows_eventually_subset (openCategoricalSimplex_isOpen d)
    q.val q.property (fun n => (R n : ℝ))
    (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun _ => Real.sqrt_nonneg _) hradius] with n hn
  congr 1
  symm
  exact privateMinimaxRisk_subtype
    (fun θ : E d => Measure.count.withDensity fun x => (categoricalDQM d).density θ x)
    id n (ρ n) W (U := openCategoricalSimplex d)
    (T := {θ | ∃ u : E d, ‖u‖ ≤ (R n : ℝ) ∧ θ = q.val +
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u})
    (by rintro θ ⟨u, hu, rfl⟩; exact hn u hu)

include hρ hR hbudget hradius in
/-- Full-probability squared-error sampling minimax constant under the actual family.
The quadratic identity in `categoricalFullProbabilityWeight_quadratic` includes
baseline-cell error, so no probability coordinate is omitted from the loss. -/
theorem categoricalFullProbability_sampling_minimax_tendsto
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n)
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d))
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (ENNReal.ofReal (1 - ∑ a, (categoricalWeight q.val a)^2))) := by
  have hw : PositiveSemidefinite ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) :=
    (operatorMatrix_posSemidef_iff _).mp (by
      rw [(operatorMatrix d).apply_symm_apply]
      exact (categoricalFullProbabilityWeight_posDef d).posSemidef)
  simpa only [(operatorMatrix d).apply_symm_apply, categoricalFullProbabilityWeight_trace] using
    categoricalSampling_minimax_tendsto q
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) R ρ hρ hR hbudget hradius hw hnρ

end Local
end FormalDP
end

end

section

/-! Full-probability squared-loss categorical efficiency under the actual model.
Manuscript: `prop:categorical-prob`, `eq:trans-categorical-euclidean-constant`.
The global closed-simplex risk problem remains distinct from this local theorem. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {d : ℕ}

/-- The exact full-probability local minimax constant for every privacy share.
The weight represents the error in every cell, including the baseline. -/
theorem categoricalFullProbability_local_minimax_tendsto (q : CategoricalParameter d)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n)
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d))
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (ENNReal.ofReal (β * (1 - ∑ a, (categoricalWeight q.val a)^2) + (1 - β) * d))) := by
  have hw : PositiveSemidefinite ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) :=
    (operatorMatrix_posSemidef_iff _).mp (by
      rw [(operatorMatrix d).apply_symm_apply]
      exact (categoricalFullProbabilityWeight_posDef d).posSemidef)
  have ht := categoricalLocal_minimax_tendsto q
    ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) R ρ hρ hR hbudget hradius hβ hshare hw
  change Tendsto _ _ (𝓝 (unifiedEfficiencyConstant (categoricalProbabilityScore q)
    (operatorMatrix d ((operatorMatrix d).symm (categoricalFullProbabilityWeight d))) hβ)) at ht
  rwa [(operatorMatrix d).apply_symm_apply, categoricalFullProbability_unified_constant] at ht

end FormalDP
end

end

section

/-! The manuscript's actual full-probability Gaussian histogram and simplex projection.
Manuscript: `eq:trans-categorical-global-constant` and the preceding privacy endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix
namespace FormalDP
attribute [local instance] Classical.propDecidable

namespace CategoricalGaussianConfiguration
variable {d : ℕ} (C : CategoricalGaussianConfiguration d)

/-- The raw release is the empirical histogram plus an independent Gaussian. -/
theorem estimator_kernel (n : ℕ) (ρ : ℝ) (S : Dataset (Option (Fin d)) n) :
    (C.estimator n ρ).kernel S =
      (coordinateGaussian (0 : E d)
        (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)))).map
      (fun z => (n : ℝ)⁻¹ • ∑ i, categoricalIndicatorVector (S i) + C.equiv.symm z) := by
  rw [estimator, Mechanism.postprocess_apply, gaussianEmpiricalMean_apply,
    coordinateGaussian_eq_add_noise, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [empiricalMean, statistic, categoricalLinearStatistic,
    ← map_sum]

/-- Full-coordinate Gaussian noise factor, with every column in the zero-sum space. -/
def fullNoiseFactor : Matrix (Option (Fin d)) (Fin d) ℝ :=
  categoricalBaselineMatrix d * operatorMatrix d (C.equiv.symm : E d →L[ℝ] E d)

/-- Restoring the baseline preserves the exact additive output identity. -/
theorem fullProbability_add_noise (q z : E d) :
    categoricalWeight (q + C.equiv.symm z).ofLp =
      categoricalWeight q.ofLp + C.fullNoiseFactor *ᵥ z.ofLp := by
  rw [fullNoiseFactor, ← Matrix.mulVec_mulVec, operatorMatrix_mulVec,
    categoricalBaselineMatrix_mulVec]
  funext a
  cases a <;> simp [categoricalWeight, Finset.sum_add_distrib]; ring

theorem fullNoiseFactor_zeroSum (z : E d) :
    ∑ a, (C.fullNoiseFactor *ᵥ z.ofLp) a = 0 := by
  rw [fullNoiseFactor, ← Matrix.mulVec_mulVec, categoricalBaselineMatrix_mulVec]
  simp [Fintype.sum_option]

theorem fullNoiseFactor_gram :
    C.fullNoiseFactor * C.fullNoiseFactor.transpose =
      (2 : ℝ) • (1 - ((d : ℝ) + 1)⁻¹ •
        Matrix.vecMulVec (fun _ => 1) (fun _ => 1)) := by
  have he : operatorMatrix d (C.equiv.symm : E d →L[ℝ] E d) *
      (operatorMatrix d (C.equiv.symm : E d →L[ℝ] E d)).transpose =
      (categoricalSimplexGram d)⁻¹ := by
    rw [operatorMatrix_equiv_symm, ← C.gram_eq,
      Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  simp only [fullNoiseFactor, Matrix.transpose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (categoricalBaselineMatrix d).transpose,
    he, categoricalSimplexGram_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [categoricalBaselineMatrix_fullWeight_inv]

/-- Exact law of the full-coordinate noise: isotropic on the zero-sum tangent space. -/
theorem fullNoise_law (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (coordinateGaussian (0 : E d)
      (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)))).map
        (gaussianMatrixMap C.fullNoiseFactor) =
    multivariateGaussian 0
      ((1 / ((n : ℝ)^2 * ρ)) •
        (1 - ((d : ℝ) + 1)⁻¹ • Matrix.vecMulVec (fun _ => 1) (fun _ => 1))) := by
  let v := Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2))
  rw [coordinateGaussian_zero_eq_scaled_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hh := multivariateGaussian_map_matrix (0 : EuclideanSpace ℝ (Fin d))
    1 Matrix.PosSemidef.one ((Real.sqrt (v : ℝ)) • C.fullNoiseFactor)
  simp only [multivariateGaussian_zero_one, map_zero] at hh
  have hf : (gaussianMatrixMap C.fullNoiseFactor ∘ (fun z : E d => Real.sqrt (v : ℝ) • z)) =
      gaussianMatrixMap ((Real.sqrt (v : ℝ)) • C.fullNoiseFactor) := by
    funext z
    apply PiLp.ext
    intro i
    simp [gaussianMatrixMap_apply, Matrix.smul_mulVec]
  change (stdGaussian (E d)).map
    (gaussianMatrixMap C.fullNoiseFactor ∘ (fun z : E d => Real.sqrt (v : ℝ) • z)) = _
  rw [hf, hh]
  simp only [Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, C.fullNoiseFactor_gram]
  have hc : Real.sqrt (v : ℝ) * (Real.sqrt (v : ℝ) * 2) = 1 / ((n : ℝ)^2 * ρ) := by
    calc
      _ = (v : ℝ) * 2 := by
        have hs : Real.sqrt (v : ℝ)^2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
        nlinarith only [hs]
      _ = _ := ?_
    change (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ) * 2 = _
    rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hρ]
    ring
  rw [hc]

end CategoricalGaussianConfiguration

private theorem categorical_fullWeight_posDef (d : ℕ) :
    PositiveDefinite ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) := by
  apply (operatorMatrix_posDef_iff _).mp
  simpa using categoricalFullProbabilityWeight_posDef d

/-- Euclidean projection of the full probability vector, in baseline coordinates. -/
def categoricalFullProbabilityProjection (d : ℕ) : E d → E d :=
  weightedCompactProjection ((operatorMatrix d).symm (categoricalFullProbabilityWeight d))
    (categorical_fullWeight_posDef d) (closedCategoricalSimplex_isCompact d)
    (closedCategoricalSimplex_nonempty d) (closedCategoricalSimplex_convex d)

@[fun_prop] theorem categoricalFullProbabilityProjection_continuous (d : ℕ) :
    Continuous (categoricalFullProbabilityProjection d) :=
  weightedCompactProjection_continuous _ _ _ _ _

theorem categoricalFullProbabilityProjection_mem (d : ℕ) (x : E d) :
    categoricalFullProbabilityProjection d x ∈ closedCategoricalSimplex d :=
  weightedCompactProjection_mem _ _ _ _ _ x

/-- This is the full-vector Euclidean nearest point, including the omitted
baseline coordinate; it is not Euclidean projection in the free coordinates. -/
theorem categoricalFullProbabilityProjection_minimizes {d : ℕ} (x : E d)
    (q : ClosedCategoricalParameter d) :
    (∑ a, (categoricalWeight (categoricalFullProbabilityProjection d x) a -
      categoricalWeight x a)^2) ≤
    ∑ a, (categoricalWeight q.val a - categoricalWeight x a)^2 := by
  have hp := weightedCompactProjection_minimizes
    ((operatorMatrix d).symm (categoricalFullProbabilityWeight d))
    (categorical_fullWeight_posDef d) (closedCategoricalSimplex_isCompact d)
    (closedCategoricalSimplex_nonempty d) (closedCategoricalSimplex_convex d) x q.property
  change quadraticLoss _ x (categoricalFullProbabilityProjection d x) ≤
    quadraticLoss _ x q.val at hp
  unfold quadraticLoss at hp
  rw [← operatorMatrix_quadratic, ← operatorMatrix_quadratic] at hp
  simp only [ContinuousLinearEquiv.apply_symm_apply, star_trivial] at hp
  have h1 := categoricalFullProbabilityWeight_quadratic
    (categoricalFullProbabilityProjection d x) x
  have h2 := categoricalFullProbabilityWeight_quadratic q.val x
  simp only [WithLp.ofLp_sub] at hp h1 h2
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ at hp
  rw [h1, h2] at hp
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hp

namespace CategoricalGaussianConfiguration
variable {d : ℕ} (C : CategoricalGaussianConfiguration d)

/-- The fixed Gaussian configuration followed by the original simplex projection.
A nonpositive budget uses a fixed valid probability vector. -/
def projectedEstimator (n : ℕ) (ρ : ℝ) : EstimatorKernel (Option (Fin d)) n d :=
  if 0 < ρ then (C.estimator n ρ).postprocess (categoricalFullProbabilityProjection d)
    (categoricalFullProbabilityProjection_continuous d).measurable
  else Mechanism.deterministic (fun _ => (categoricalUniformParameter d).val) measurable_const

/-- Exact output kernel of the original projected Gaussian histogram. -/
theorem projectedEstimator_kernel (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (S : Dataset (Option (Fin d)) n) :
    (C.projectedEstimator n ρ).kernel S =
      (coordinateGaussian (0 : E d)
        (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)))).map
      (fun z => categoricalFullProbabilityProjection d
        ((n : ℝ)⁻¹ • ∑ i, categoricalIndicatorVector (S i) + C.equiv.symm z)) := by
  rw [projectedEstimator, ite_eq_left hρ, Mechanism.postprocess_apply, C.estimator_kernel,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem projectedEstimator_isZCDP (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsZCDP (C.projectedEstimator n ρ) ρ := by
  unfold projectedEstimator
  split_ifs with hp
  · exact IsZCDP.postprocess _ (C.estimator_isZCDP n hp) _ _
  · exact isZCDP_constant_estimator _ _ _ hρ

theorem projectedEstimator_output_simplex (n : ℕ) (ρ : ℝ)
    (S : Dataset (Option (Fin d)) n) :
    (C.projectedEstimator n ρ).kernel S (closedCategoricalSimplex d) = 1 := by
  unfold projectedEstimator
  split_ifs with hp
  · rw [Mechanism.postprocess_apply, Measure.map_apply
      (categoricalFullProbabilityProjection_continuous d).measurable
      (closedCategoricalSimplex_isCompact d).isClosed.measurableSet]
    have he : categoricalFullProbabilityProjection d ⁻¹' closedCategoricalSimplex d = univ :=
      Set.eq_univ_iff_forall.mpr (categoricalFullProbabilityProjection_mem d)
    rw [he, measure_univ]
  · rw [Mechanism.deterministic_apply]
    simp [show (categoricalUniformParameter d).val ∈ closedCategoricalSimplex d from
      (CategoricalParameter.toClosed (categoricalUniformParameter d)).property]

theorem projectedEstimator_risk_le (q : ClosedCategoricalParameter d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    iidQuadraticRisk closedCategoricalLaw Subtype.val (C.projectedEstimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) q ≤
    iidQuadraticRisk closedCategoricalLaw Subtype.val (C.estimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) q := by
  unfold projectedEstimator
  rw [ite_eq_left hρ]
  exact mechanismRisk_weightedCompactProjection_le _ _ _
    (categorical_fullWeight_posDef d) _ _ _ q.property

theorem projectedEstimator_worstRisk_le {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.projectedEstimator n ρ)
      ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) univ ≤
      ENNReal.ofReal (((d : ℝ) / (d + 1)) / n + (d : ℝ) / ((n : ℝ)^2 * ρ)) := by
  rw [← C.estimator_worstRisk hn hρ]
  exact iSup_mono fun q => C.projectedEstimator_risk_le q.val n hρ

/-- The original projected histogram attains the global transition constant. -/
theorem projectedEstimator_global_risk_tendsto (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.projectedEstimator n (ρ n))
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) univ) atTop
      (𝓝 (ENNReal.ofReal ((d : ℝ) / (d + 1) + d / lam))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · apply (closedCategorical_global_lower ρ hρ hlam hnρ).trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall fun n => mul_le_mul_right
      (privateMinimaxRisk_le closedCategoricalLaw Subtype.val _
        (C.projectedEstimator_isZCDP n (hρ n)) _ univ) _
  · rw [← (closedCategorical_riskBound_tendsto (d := d) ρ hlam hnρ).limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    exact mul_le_mul_right (C.projectedEstimator_worstRisk_le hn hp) _

/-- The same projected histogram attains the strong-privacy constant. -/
theorem projectedEstimator_global_private_risk_tendsto (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      worstCaseQuadraticRisk closedCategoricalLaw Subtype.val (C.projectedEstimator n (ρ n))
        ((operatorMatrix d).symm (categoricalFullProbabilityWeight d)) univ) atTop
      (𝓝 (d : ℝ≥0∞)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · apply (closedCategorical_global_private_lower ρ hρ hnρ hbudget).trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall fun n => mul_le_mul_right
      (privateMinimaxRisk_le closedCategoricalLaw Subtype.val _
        (C.projectedEstimator_isZCDP n (hρ n)) _ univ) _
  · rw [← (closedCategorical_private_riskBound_tendsto (d := d) ρ hnρ hbudget).limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hbudget.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    exact mul_le_mul_right (C.projectedEstimator_worstRisk_le hn hp) _

end CategoricalGaussianConfiguration

end FormalDP
end

end
