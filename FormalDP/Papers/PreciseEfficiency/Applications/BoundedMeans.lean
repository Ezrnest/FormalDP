import FormalDP.Papers.PreciseEfficiency.Reductions.FixedRadius
import FormalDP.Statistics.Models.BoundedMean
import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.Applications.Categorical.Efficiency

/-!
# Papers / PreciseEfficiency / Applications / BoundedMeans

Gaussian releases attain the asymptotic minimax risk for means of distributions on a box.
-/

section

/-! Actual Gaussian estimation of arbitrary bounded hypercube means.
Manuscript: main `prop:bounded-means`, supplement `thm:bounded-means` and
`eq:trans-bounded-mean-constants`. The sampling-dominated global minimax
endpoint and combined asymptotic equivalence are proved below. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- The estimator does not depend on the unknown distribution. -/
def boundedMeanEstimator (p : ℕ) (l r : ℝ) (hlr : l < r) (n : ℕ) (ρ : ℝ) :
    EstimatorKernel (MeanBox p l r) n p :=
  (gaussianEmpiricalMean (boundedMeanStatistic p l r hlr) n ρ).postprocess
    (fun y => meanBoxScale p l r • y) (measurable_id.const_smul (meanBoxScale p l r))

theorem boundedMeanEstimator_isZCDP (hlr : l < r) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsZCDP (boundedMeanEstimator p l r hlr n ρ) ρ :=
  gaussianEmpiricalMean_postprocess_isZCDP _ n ρ hρ _ _

/-- Exact actual risk: marginal sampling variances plus calibrated Gaussian trace.
This includes arbitrary dependence between the coordinates and p=0. -/
theorem boundedMeanEstimator_risk (P : BoundedMeanLaw p l r) (hlr : l < r)
    {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    iidQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean (boundedMeanEstimator p l r hlr n ρ) (ContinuousLinearMap.id ℝ (E p)) P =
      ENNReal.ofReal ((∑ i : Fin p, variance (fun x : MeanBox p l r => x.val i)
        (P : Measure (MeanBox p l r))) / n + (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ))) := by
  have ht := scaledGaussianMean_risk (P := (P : Measure (MeanBox p l r)))
    (boundedMeanStatistic p l r hlr) (meanBoxScale p l r) hn hρ
  rw [boundedMeanStatistic_mean, smul_smul, mul_inv_cancel₀ (meanBoxScale_pos hlr).ne', one_smul,
    boundedMeanStatistic_trace] at ht
  change quadraticRisk _ _ _ _ = _
  rw [boundedMeanEstimator, ht]
  congr 1
  rw [mul_add]
  have hc : (meanBoxScale p l r)^2 * ((meanBoxScale p l r)⁻¹)^2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (meanBoxScale_pos hlr).ne', one_pow]
  calc
    _ = ((∑ i : Fin p, variance (fun x : MeanBox p l r => x.val i) (P : Measure (MeanBox p l r))) / n) +
        ((p : ℝ) * (meanBoxScale p l r)^2) / (2 * ((n : ℝ)^2 * ρ)) := by
      rw [mul_div_assoc, ← mul_assoc, hc, one_mul]
      ring
    _ = _ := by rw [meanBoxScale_dimension_sq]

/-- Uniform finite-sample risk upper bound over every probability law on the box. -/
theorem boundedMeanEstimator_worstRisk_le (hlr : l < r) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean (boundedMeanEstimator p l r hlr n ρ) (ContinuousLinearMap.id ℝ (E p)) Set.univ ≤
      ENNReal.ofReal ((p : ℝ) * (r - l)^2 / (4 * n) +
        (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ))) := by
  apply iSup_le
  intro P
  rw [boundedMeanEstimator_risk P.val hlr hn hρ]
  apply ENNReal.ofReal_le_ofReal
  have hh := div_le_div_of_nonneg_right (boundedMean_sampling_le P.val) (show 0 ≤ (n : ℝ) by positivity)
  rw [div_div] at hh
  linarith

/-- Finite-sample minimax upper bound with the estimator selected before the law. -/
theorem boundedMean_minimax_le (hlr : l < r) {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean n ρ (ContinuousLinearMap.id ℝ (E p)) Set.univ ≤
      ENNReal.ofReal ((p : ℝ) * (r - l)^2 / (4 * n) +
        (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ))) := by
  exact (privateMinimaxRisk_le _ boundedMean (boundedMeanEstimator p l r hlr n ρ)
    (boundedMeanEstimator_isZCDP hlr n hρ) _ Set.univ).trans (boundedMeanEstimator_worstRisk_le hlr hn hρ)

/-- The finite-sample upper bound is the exact maximum risk of this one estimator.
A two-corner law attains it, even though the model allows every dependent vector law. -/
theorem boundedMeanEstimator_worstRisk_eq (hlr : l < r) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean (boundedMeanEstimator p l r hlr n ρ) (ContinuousLinearMap.id ℝ (E p)) Set.univ =
      ENNReal.ofReal ((p : ℝ) * (r - l)^2 / (4 * n) +
        (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ))) := by
  apply le_antisymm (boundedMeanEstimator_worstRisk_le hlr hn hρ)
  have hh := le_worstCaseQuadraticRisk
    (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r))) boundedMean
    (boundedMeanEstimator p l r hlr n ρ) (ContinuousLinearMap.id ℝ (E p)) Set.univ
    (boundedMeanEndpointLaw p l r hlr.le (CategoricalParameter.toClosed (categoricalUniformParameter 1))) (Set.mem_univ _)
  rw [boundedMeanEstimator_risk _ hlr hn hρ, boundedMeanEndpointLaw_sampling_max hlr, div_div] at hh
  exact hh

/-- A version valid also at zero budgets: use a constant output for those terms. -/
def privateBoundedMeanEstimator (p : ℕ) (l r : ℝ) (hlr : l < r) (n : ℕ) (ρ : ℝ) :
    EstimatorKernel (MeanBox p l r) n p :=
  if 0 < ρ then boundedMeanEstimator p l r hlr n ρ else
    Mechanism.deterministic (fun _ : Dataset (MeanBox p l r) n => (0 : E p)) measurable_const

/-- Every term is private at its own budget, including the initial zero-budget prefix. -/
theorem privateBoundedMeanEstimator_isZCDP (hlr : l < r) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsZCDP (privateBoundedMeanEstimator p l r hlr n ρ) ρ := by
  by_cases hp : 0 < ρ
  · simpa only [privateBoundedMeanEstimator, ite_eq_left hp] using boundedMeanEstimator_isZCDP (p := p) hlr n hp
  · simpa only [privateBoundedMeanEstimator, ite_eq_right hp] using
      isZCDP_constant_estimator (X := MeanBox p l r) n (0 : E p) ρ hρ

end FormalDP
end

end

section

/-! The same actual bounded-mean estimator attains the stated global upper
constants in both regimes. Matching minimax lower bounds are separate. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- Finite positive transition limit of the sharp finite-sample risk bound. -/
theorem boundedMean_transition_bound_tendsto (ρ : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * ENNReal.ofReal
      ((p : ℝ) * (r - l)^2 / (4 * n) + (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
  have ht : Tendsto (fun n : ℕ => (p : ℝ) * (r - l)^2 / 4 +
      (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ) * ρ n))) atTop
      (𝓝 ((p : ℝ) * (r - l)^2 / 4 + (p : ℝ)^2 * (r - l)^2 / (2 * lam))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div (hnρ.const_mul 2) (by positivity))
  have he : (p : ℝ) * (r - l)^2 / 4 + (p : ℝ)^2 * (r - l)^2 / (2 * lam) =
      (r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam)) := by ring
  rw [he] at ht
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only [Function.comp_def]
  field_simp

/-- Strong-privacy normalization of the same bound, using the original budget
conditions n*rho->0 and n^2*rho->infinity. -/
theorem boundedMean_private_bound_tendsto (ρ : ℕ → ℝ)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) * ENNReal.ofReal
      ((p : ℝ) * (r - l)^2 / (4 * n) + (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
  have ht : Tendsto (fun n : ℕ => (p : ℝ) * (r - l)^2 / 4 * ((n : ℝ) * ρ n) +
      (p : ℝ)^2 * (r - l)^2 / 2) atTop (𝓝 ((p : ℝ)^2 * (r - l)^2 / 2)) := by
    simpa only [mul_zero, zero_add] using (hnρ.const_mul ((p : ℝ) * (r - l)^2 / 4)).add_const
      ((p : ℝ)^2 * (r - l)^2 / 2)
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp ht).congr'
  filter_upwards [hbudget.eventually_gt_atTop 0] with n hb
  rw [← ENNReal.ofReal_mul hb.le]
  apply congrArg ENNReal.ofReal
  have hn0 : (n : ℝ) ≠ 0 := by intro h; simp [h] at hb
  have hρ0 : ρ n ≠ 0 := by intro h; simp [h] at hb
  dsimp only [Function.comp_def]
  field_simp

/-! The missing λ = ∞ endpoint. -/

/-- Sampling-dominated normalization of the sharp finite-sample risk bound. -/
theorem boundedMean_sampling_bound_tendsto (ρ : ℕ → ℝ)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * ENNReal.ofReal
      ((p : ℝ) * (r - l)^2 / (4 * n) +
        (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4))) := by
  have ht : Tendsto (fun n : ℕ => (p : ℝ) * (r - l)^2 / 4 +
      ((p : ℝ)^2 * (r - l)^2 / 2) * ((n : ℝ) * ρ n)⁻¹) atTop
      (𝓝 ((p : ℝ) * (r - l)^2 / 4)) := by
    have hi : Tendsto (fun n : ℕ => ((n : ℝ) * ρ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnρ
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hi))
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp ht).congr'
  filter_upwards [hnρ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb0 : (n : ℝ) * ρ n ≠ 0 := ne_of_gt hb
  dsimp only [Function.comp_def]
  field_simp

/-- The fixed Gaussian release attains the sampling endpoint with its exact
finite-sample worst risk. -/
theorem boundedMeanEstimator_sampling_risk_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean (boundedMeanEstimator p l r hlr n (ρ n))
        (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4))) := by
  apply (boundedMean_sampling_bound_tendsto (p := p) (l := l) (r := r) ρ hnρ).congr'
  filter_upwards [hnρ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hp : 0 < ρ n := by nlinarith
  rw [boundedMeanEstimator_worstRisk_eq hlr hn hp]

/-- Actual uniform risk of the fixed Gaussian estimator in the transition regime. -/
theorem boundedMeanEstimator_transition_risk_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean (boundedMeanEstimator p l r hlr n (ρ n)) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
  apply (boundedMean_transition_bound_tendsto ρ hlam hnρ).congr'
  filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
  rw [boundedMeanEstimator_worstRisk_eq hlr hn hp]

/-- Actual uniform risk of the same Gaussian estimator in the strong privacy regime. -/
theorem boundedMeanEstimator_private_risk_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean (boundedMeanEstimator p l r hlr n (ρ n)) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
  apply (boundedMean_private_bound_tendsto ρ hnρ hbudget).congr'
  filter_upwards [hbudget.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
  rw [boundedMeanEstimator_worstRisk_eq hlr hn hp]

/-- Divergence of the total privacy information removes all zero-budget exceptions. -/
theorem privateBoundedMeanEstimator_eventually_eq (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    ∀ᶠ n in atTop, privateBoundedMeanEstimator p l r hlr n (ρ n) = boundedMeanEstimator p l r hlr n (ρ n) := by
  filter_upwards [hbudget.eventually_gt_atTop 0] with n hb
  have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
  simp only [privateBoundedMeanEstimator, ite_eq_left hp]

/-- The everywhere-private bounded-mean estimator attains the transition upper constant. -/
theorem privateBoundedMeanEstimator_transition_risk_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean (privateBoundedMeanEstimator p l r hlr n (ρ n)) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
  apply (boundedMeanEstimator_transition_risk_tendsto hlr ρ hρ hlam hnρ).congr'
  have hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop := by
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hlam hnρ using 1
    ext n; ring
  filter_upwards [privateBoundedMeanEstimator_eventually_eq (p := p) hlr ρ hρ hb] with n hn
  rw [hn]

/-- The same everywhere-private estimator attains the strong-privacy upper constant. -/
theorem privateBoundedMeanEstimator_private_risk_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      worstCaseQuadraticRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean (privateBoundedMeanEstimator p l r hlr n (ρ n)) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
  apply (boundedMeanEstimator_private_risk_tendsto hlr ρ hρ hnρ hbudget).congr'
  filter_upwards [privateBoundedMeanEstimator_eventually_eq (p := p) hlr ρ hρ hbudget] with n hn
  rw [hn]

end FormalDP
end

end

section

/-! Scalar bounded-mean efficiency via the actual two-endpoint experiment. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {l r : ℝ}

/-- Convert a scalar mean estimate back to its endpoint probability coordinate. -/
def boundedScalarProbabilityEstimate (l r : ℝ) (z : E 1) : E 1 :=
  (r - l)⁻¹ • (z - WithLp.toLp 2 (fun _ => l))

/-- The change of target is exact for all estimator outputs, not only outputs
inside the interval. W=2 in the binary full-probability coordinates. -/
theorem boundedScalar_probability_loss (hlr : l < r) (q : ClosedCategoricalParameter 1) (z : E 1) :
    ENNReal.ofReal ((r - l)^2 / 2) * quadraticLoss
      ((operatorMatrix 1).symm (categoricalFullProbabilityWeight 1)) q.val
      (boundedScalarProbabilityEstimate l r z) =
    quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
      (boundedMean (boundedMeanEndpointLaw 1 l r hlr.le q)) z := by
  rw [boundedMeanEndpointLaw_mean, quadraticLoss_matrix,
    (operatorMatrix 1).apply_symm_apply]
  rw [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  simp [categoricalFullProbabilityWeight, boundedScalarProbabilityEstimate,
    dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hd := (sub_pos.mpr hlr).ne'
  field_simp
  ring

/-- A finite-sample comparison between two actual private minimax experiments. -/
theorem boundedScalar_categorical_minimax_le (hlr : l < r) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal ((r - l)^2 / 2) *
      privateMinimaxRisk closedCategoricalLaw Subtype.val n ρ
        ((operatorMatrix 1).symm (categoricalFullProbabilityWeight 1)) Set.univ ≤
    privateMinimaxRisk (fun P : BoundedMeanLaw 1 l r => (P : Measure (MeanBox 1 l r)))
      boundedMean n ρ (ContinuousLinearMap.id ℝ (E 1)) Set.univ := by
  apply privateMinimaxRisk_embedding_le _ closedCategoricalLaw boundedMean Subtype.val
    (boundedMeanEndpointLaw 1 l r hlr.le) (meanBoxEndpoint 1 l r hlr.le) (measurable_of_finite _)
    (fun _ => rfl) (boundedScalarProbabilityEstimate l r) (by unfold boundedScalarProbabilityEstimate; fun_prop)
    _ _ Set.univ Set.univ (fun _ _ => Set.mem_univ _) _ _ n hρ
  intro q _ z
  exact (boundedScalar_probability_loss hlr q z).le

/-- Exact global scalar transition efficiency over every interval-supported law.
The lower bound uses the full closed two-point class and the actual mean target. -/
theorem boundedScalar_transition_minimax_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun P : BoundedMeanLaw 1 l r => (P : Measure (MeanBox 1 l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E 1)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 * (1 / 4 + 1 / (2 * lam))))) := by
  have hl := ENNReal.Tendsto.const_mul (closedCategorical_global_minimax_tendsto (d := 1) ρ hρ hlam hnρ)
    (a := ENNReal.ofReal ((r - l)^2 / 2)) (Or.inr ENNReal.ofReal_ne_top)
  have he : ENNReal.ofReal ((r - l)^2 / 2) * ENNReal.ofReal ((1 : ℝ) / 2 + 1 / lam) =
      ENNReal.ofReal ((r - l)^2 * (1 / 4 + 1 / (2 * lam))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  norm_num only [Nat.cast_one] at hl
  rw [he] at hl
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · rw [← hl.liminf_eq]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    simpa only [mul_left_comm] using
      mul_le_mul_right (boundedScalar_categorical_minimax_le hlr n (hρ n)) (ENNReal.ofReal (n : ℝ))
  · have hu := boundedMean_transition_bound_tendsto (p := 1) (l := l) (r := r) ρ hlam hnρ
    norm_num only [Nat.cast_one, one_pow, one_div] at hu ⊢
    rw [← hu.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    simpa only [Nat.cast_one, one_pow, one_mul] using
      mul_le_mul_right (boundedMean_minimax_le (p := 1) hlr hn hp) (ENNReal.ofReal (n : ℝ))

/-- Scalar global strong-privacy efficiency, over all interval-supported laws.
Initial zero budgets are allowed; n^2*rho must diverge. -/
theorem boundedScalar_private_minimax_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk (fun P : BoundedMeanLaw 1 l r => (P : Measure (MeanBox 1 l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E 1)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 / 2))) := by
  have hl := ENNReal.Tendsto.const_mul
    (closedCategorical_global_private_minimax_tendsto (d := 1) ρ hρ hnρ hbudget)
    (a := ENNReal.ofReal ((r - l)^2 / 2)) (Or.inr ENNReal.ofReal_ne_top)
  simp only [Nat.cast_one, mul_one] at hl
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · rw [← hl.liminf_eq]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    simpa only [mul_left_comm] using mul_le_mul_right
      (boundedScalar_categorical_minimax_le hlr n (hρ n)) (ENNReal.ofReal ((n : ℝ)^2 * ρ n))
  · have hu := boundedMean_private_bound_tendsto (p := 1) (l := l) (r := r) ρ hnρ hbudget
    simp only [Nat.cast_one, one_pow, one_mul] at hu
    rw [← hu.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hbudget.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    simpa only [Nat.cast_one, one_pow, one_mul] using
      mul_le_mul_right (boundedMean_minimax_le (p := 1) hlr hn hp) (ENNReal.ofReal ((n : ℝ)^2 * ρ n))

end FormalDP
end

end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Exact information coefficient of the actual product Bernoulli center law.
The parametric DQM and global minimax connections are separate obligations. -/
theorem productBernoulliCenter_informationCoefficient (hp : 0 < p) :
    informationCoefficient (productBernoulliScore (productBernoulliCenter p)) = 1 := by
  rw [fixedRadius_informationCoefficient _ hp (by norm_num : (0 : ℝ) < 4)
    (Filter.Eventually.of_forall productBernoulliCenter_score_norm_sq)
    productBernoulliCenter_fisherOperator productBernoulliCenter_score_symmetric]
  norm_num

/-- Fixed-distribution variational benchmark for the genuine product endpoint
submodel, with canonical Bernoulli score and kappa=4. -/
theorem productBernoulliCenter_unifiedConstant (hp : 0 < p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant (productBernoulliScore (productBernoulliCenter p))
      (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
        ENNReal.ofReal (β * (p : ℝ) / 4 + (1 - β) * (p : ℝ)^2 / 2) := by
  rw [fixedRadius_unifiedEfficiencyConstant _ hp (by norm_num : (0 : ℝ) < 4)
    (Filter.Eventually.of_forall productBernoulliCenter_score_norm_sq)
    productBernoulliCenter_fisherOperator productBernoulliCenter_score_symmetric hβ]
  congr 1
  ring

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {p : ℕ}

/-- The full-beta benchmark is now attached to the actual DQM family, rather
than only to a fixed-distribution centered score interface. -/
theorem productBernoulliDQM_center_unifiedConstant (hp : 0 < p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant ((productBernoulliDQM p).score (productBernoulliCenter p))
      (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
        ENNReal.ofReal (β * (p : ℝ) / 4 + (1 - β) * (p : ℝ)^2 / 2) := by
  have hr : ∀ᵐ y ∂(Measure.count : Measure (Fin p → Bool)).withDensity
      (fun y => ((productBernoulliDQM p).density (productBernoulliCenter p).val y : ℝ≥0∞)),
      ‖((productBernoulliDQM p).score (productBernoulliCenter p)).toFun y‖^2 = (p : ℝ) * 4 :=
    Filter.Eventually.of_forall productBernoulliCenter_score_norm_sq
  rw [fixedRadius_unifiedEfficiencyConstant _ hp (by norm_num : (0 : ℝ) < 4)
    hr productBernoulliDQM_center_fisher productBernoulliDQM_center_symmetric hβ]
  congr 1
  ring

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- Inverse affine target transformation, defined for every possible output. -/
def boundedMeanProbabilityEstimate (l r : ℝ) (z : E p) : E p :=
  (r - l)⁻¹ • (z - WithLp.toLp 2 (fun _ => l))

/-- The endpoint submodel changes squared loss by exactly the squared side length. -/
theorem boundedMean_product_probability_loss (hlr : l < r)
    (q : ProductBernoulliParameter p) (z : E p) :
    ENNReal.ofReal ((r - l)^2) * quadraticLoss (ContinuousLinearMap.id ℝ (E p))
      q.val (boundedMeanProbabilityEstimate l r z) =
    quadraticLoss (ContinuousLinearMap.id ℝ (E p))
      (boundedMean (boundedMeanProductLaw p l r hlr.le q)) z := by
  have hd : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  have he : boundedMeanProbabilityEstimate l r z - q.val =
      (r - l)⁻¹ • (z - meanBoxMeanMap p l r q.val) := by
    simp only [boundedMeanProbabilityEstimate, meanBoxMeanMap, smul_sub, smul_add,
      smul_smul, inv_mul_cancel₀ hd, one_smul]
    abel
  rw [boundedMeanProductLaw_mean]
  simp only [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [he, norm_smul, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp

/-- Full-input privacy survives the actual box endpoint embedding in every dimension. -/
theorem boundedMean_product_minimax_le (hlr : l < r) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (S : Set (ProductBernoulliParameter p)) :
    ENNReal.ofReal ((r - l)^2) * privateMinimaxRisk productBernoulliLaw Subtype.val
      n ρ (ContinuousLinearMap.id ℝ (E p)) S ≤
    privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean n ρ (ContinuousLinearMap.id ℝ (E p)) Set.univ := by
  apply privateMinimaxRisk_embedding_le _ productBernoulliLaw boundedMean Subtype.val
    (boundedMeanProductLaw p l r hlr.le) (meanBoxProductEndpoint p l r hlr.le)
    (measurable_of_finite _) (fun _ => rfl) (boundedMeanProbabilityEstimate l r)
    (by unfold boundedMeanProbabilityEstimate; fun_prop) _ _ S Set.univ
    (fun _ _ => Set.mem_univ _) _ _ n hρ
  intro q _ z
  exact (boundedMean_product_probability_loss hlr q z).le

/-- Ambient DQM risks compare to the full box class whenever the risk window
lies inside the probability domain; no law outside that domain is used. -/
theorem boundedMean_product_local_minimax_le (hlr : l < r) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {T : Set (E p)} (hT : T ⊆ openBernoulliCube p) :
    ENNReal.ofReal ((r - l)^2) * privateMinimaxRisk
      (fun θ => (Measure.count : Measure (Fin p → Bool)).withDensity
        (fun y => ((productBernoulliDQM p).density θ y : ℝ≥0∞))) id
      n ρ (ContinuousLinearMap.id ℝ (E p)) T ≤
    privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean n ρ (ContinuousLinearMap.id ℝ (E p)) Set.univ := by
  rw [← privateMinimaxRisk_subtype _ id n ρ _ hT]
  simp only [productBernoulliDQM_law, id_eq]
  exact boundedMean_product_minimax_le hlr n hρ _

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- Finite-transition matching lower bound from the interior product model. -/
theorem boundedMean_transition_lower (hp : 0 < p) (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
          boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop := by
  let β := lam / (1 + lam)
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · dsimp [β]; apply (div_le_one (by positivity)).mpr; linarith
  have hs := finiteTransition_scales ρ hρ hlam hnρ (β := β) rfl
  let R : ℕ → ℝ≥0 := fun n => ⟨Real.sqrt (privacyLocalRate n (ρ n)), Real.sqrt_nonneg _⟩
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hs.1
  have hr : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0) := by
    change Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n)) / privacyLocalRate n (ρ n)) atTop (𝓝 0)
    simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n))) atTop atTop from hR)
  let W := ContinuousLinearMap.id ℝ (E p)
  have hW : PositiveSemidefinite W := by
    refine ⟨?_, fun h => ?_⟩
    · simp [W]
    · simp [W]
  have hmat : operatorMatrix p W = 1 := LinearMap.toMatrix_id _
  have ht := (productBernoulliDQM p).transitionLocal_minimax_lower
    (productBernoulliDQM_densityL1_contDiff 1) (productBernoulliCenter p)
    W hW R ρ hρ hR hs.2.1 hr hlam hnρ hβ rfl
  rw [hmat, productBernoulliDQM_center_unifiedConstant hp hβ] at ht
  have he : ENNReal.ofReal β⁻¹ *
      ENNReal.ofReal (β * (p : ℝ) / 4 + (1 - β) * (p : ℝ)^2 / 2) =
      ENNReal.ofReal ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [β]
    field_simp
    ring
  rw [he] at ht
  have hl := mul_le_mul_right ht (ENNReal.ofReal ((r-l)^2))
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hl
  apply hl.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  have hτ : ∀ᶠ n in atTop, privacyPriorRate n (ρ n) ≠ 0 := by
    filter_upwards [hs.1.eventually_gt_atTop 0] with n hn
    have hh : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
    exact_mod_cast hh
  filter_upwards [localParameterWindow_eventually_subset (openBernoulliCube_isOpen p)
    (productBernoulliCenter p).val (productBernoulliCenter p).property R
    (fun n => privacyPriorRate n (ρ n)) hτ hr] with n hn
  rw [mul_left_comm]
  exact mul_le_mul_right (boundedMean_product_local_minimax_le hlr n (hρ n) hn) (ENNReal.ofReal (n : ℝ))

/-- Strong-privacy matching lower bound, allowing initial zero budgets. -/
theorem boundedMean_private_lower (hp : 0 < p) (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    ENNReal.ofReal ((r - l)^2 * (p : ℝ)^2 / 2) ≤
      liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
        privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
          boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop := by
  have htau := privacyLocalRate_tendsto_atTop_of_budget ρ hρ hbudget
  let R : ℕ → ℝ≥0 := fun n => ⟨Real.sqrt (privacyLocalRate n (ρ n)), Real.sqrt_nonneg _⟩
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp htau
  have hr : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0) := by
    change Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n)) / privacyLocalRate n (ρ n)) atTop (𝓝 0)
    simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n => Real.sqrt (privacyLocalRate n (ρ n))) atTop atTop from hR)
  let W := ContinuousLinearMap.id ℝ (E p)
  have hW : PositiveSemidefinite W := by
    refine ⟨?_, fun h => ?_⟩
    · simp [W]
    · simp [W]
  have hmat : operatorMatrix p W = 1 := LinearMap.toMatrix_id _
  have ht := (productBernoulliDQM p).privateLocal_minimax_lower_of_C1
    (productBernoulliCenter p) (productBernoulliDQM_densityL1_contDiff 1)
    W hW R ρ hρ hR (privacyBudget_tendsto_zero ρ hρ hnρ) htau hr
  rw [hmat, ← unifiedEfficiencyConstant_zero, productBernoulliDQM_center_unifiedConstant hp] at ht
  norm_num only [zero_mul, sub_zero, one_mul, zero_div, zero_add] at ht
  have hl := mul_le_mul_right ht (ENNReal.ofReal ((r-l)^2))
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hl
  rw [← mul_div_assoc] at hl
  apply hl.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  have hτ : ∀ᶠ n in atTop, privacyPriorRate n (ρ n) ≠ 0 := by
    filter_upwards [htau.eventually_gt_atTop 0] with n hn
    have hh : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
    exact_mod_cast hh
  filter_upwards [localParameterWindow_eventually_subset (openBernoulliCube_isOpen p)
    (productBernoulliCenter p).val (productBernoulliCenter p).property R
    (fun n => privacyPriorRate n (ρ n)) hτ hr] with n hn
  simp only [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
  rw [mul_left_comm]
  exact mul_le_mul_right
    (boundedMean_product_local_minimax_le hlr n (hρ n) hn) (ENNReal.ofReal ((n : ℝ)^2 * ρ n))

/-! The ordinary sampling endpoint is obtained from the same product Bernoulli
submodel, but on an expanding root-n window. -/

/-- Sampling-dominated lower bound for the global box model. -/
theorem boundedMean_sampling_lower (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) :
    ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
        privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
          boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop := by
  let r₀ : ℕ → ℝ := fun n => (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹
  have hwide : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r₀ n) atTop atTop := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := by positivity
    dsimp [r₀]
    rw [← Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))]
    rw [Real.sqrt_sq (le_of_lt hpos)]
    field_simp
  let W := ContinuousLinearMap.id ℝ (E p)
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite W := by
    refine ⟨?_, fun h => ?_⟩
    · simp [W]
    · simp [W]
  have hFmat : (operatorMatrix p
      (fisherInformation ((productBernoulliDQM p).score (productBernoulliCenter p)))).PosDef := by
    rw [productBernoulliDQM_center_fisher, map_smul, hid]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hF : PositiveDefinite (fisherInformation ((productBernoulliDQM p).score
      (productBernoulliCenter p))) := (operatorMatrix_posDef_iff _).mp hFmat
  have ht := DQMDensityModel.sampling_expandingWindow_minimax_lower
    (productBernoulliDQM p) (productBernoulliCenter p) W hW hF r₀ ρ hρ hwide
  let T : ℕ → Set (E p) := fun n => {θ | θ ∈ openBernoulliCube p ∧
    ‖θ - (productBernoulliCenter p).val‖ ≤ r₀ n}
  have hconst : ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation ((productBernoulliDQM p).score
        (productBernoulliCenter p))))) = ENNReal.ofReal ((p : ℝ) / 4) := by
    have hWmat : operatorMatrix p W = 1 := LinearMap.toMatrix_id _
    rw [hWmat, productBernoulliDQM_center_fisher, map_smul, hid,
      finiteInverseLoss_smul_information _ Matrix.PosDef.one (by norm_num)]
    simp [finiteInverseLoss, Matrix.trace]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num [ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  rw [hconst] at ht
  have hl : ENNReal.ofReal ((p : ℝ) / 4) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
        (fun θ : E p => (Measure.count : Measure (Fin p → Bool)).withDensity
          (fun y => ((productBernoulliDQM p).density θ y : ℝ≥0∞))) id n (ρ n) W (T n)) atTop := by
    simpa [T] using ht
  have hmul := mul_le_mul_right hl (ENNReal.ofReal ((r - l)^2))
  rw [← ENNReal.ofReal_mul (sq_nonneg (r - l)),
    ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hmul
  have hscalar : (r - l)^2 * ((p : ℝ) / 4) = (p : ℝ) * (r - l)^2 / 4 := by ring
  rw [hscalar] at hmul
  apply hmul.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with n
  rw [mul_left_comm]
  exact mul_le_mul_right
    (boundedMean_product_local_minimax_le hlr n (hρ n) (by
      intro θ hθ
      exact hθ.1)) (ENNReal.ofReal (n : ℝ))

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- Exact global minimax limit at the sampling-dominated endpoint. -/
theorem boundedMean_sampling_minimax_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4))) := by
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · exact boundedMean_sampling_lower hlr ρ hρ
  · have hu := boundedMean_sampling_bound_tendsto (p := p) (l := l) (r := r) ρ hnρ
    rw [← hu.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hnρ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := by nlinarith [hρ n]
    exact mul_le_mul_right (boundedMean_minimax_le (p := p) hlr hn hp)
      (ENNReal.ofReal (n : ℝ))

/-- Cancel a common eventually finite, nonzero scale from two extended-real
limits. This is the ratio form of asymptotic equivalence used below. -/
theorem boundedMean_ratio_of_scaled_limits
    (a b s : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hA : Tendsto (fun n => s n * a n) atTop (𝓝 C))
    (hB : Tendsto (fun n => s n * b n) atTop (𝓝 C))
    (hC0 : C ≠ 0) (hCT : C ≠ ∞)
    (hs0 : ∀ᶠ n in atTop, s n ≠ 0)
    (hsT : ∀ᶠ n in atTop, s n ≠ ∞) :
    Tendsto (fun n => a n / b n) atTop (𝓝 1) := by
  have hd := ENNReal.Tendsto.div hA (Or.inl hC0) hB (Or.inl hCT)
  have hd' : Tendsto (fun n => s n * a n / (s n * b n)) atTop (𝓝 1) := by
    simpa [ENNReal.div_self hC0 hCT] using hd
  apply hd'.congr'
  filter_upwards [hs0, hsT] with n hn0 hnT
  rw [← ENNReal.mul_div_mul_left (a n) (b n) hn0 hnT]

/-- Exact global transition minimax risk over all box-supported probability laws.
Manuscript: `eq:trans-bounded-mean-constants`; includes the zero-dimensional case. -/
theorem boundedMean_transition_minimax_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) {lam : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · by_cases hp : 0 < p
    · exact boundedMean_transition_lower hp hlr ρ hρ hlam hnρ
    · have hz : p = 0 := Nat.eq_zero_of_not_pos hp
      simp only [hz, Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0),
        zero_add, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  · have hu := boundedMean_transition_bound_tendsto (p := p) (l := l) (r := r) ρ hlam hnρ
    rw [← hu.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hnρ.eventually (lt_mem_nhds hlam), eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    exact mul_le_mul_right (boundedMean_minimax_le (p := p) hlr hn hp) (ENNReal.ofReal (n : ℝ))

/-- Exact global strong-privacy minimax risk over all box-supported probability laws.
Manuscript: `thm:bounded-means`; initial zero budgets and p=0 are retained. -/
theorem boundedMean_private_minimax_tendsto (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) *
      privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · by_cases hp : 0 < p
    · simpa only [mul_comm ((r-l)^2)] using boundedMean_private_lower hp hlr ρ hρ hnρ hbudget
    · have hz : p = 0 := Nat.eq_zero_of_not_pos hp
      simp only [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
        zero_div, ENNReal.ofReal_zero]
      exact bot_le
  · have hu := boundedMean_private_bound_tendsto (p := p) (l := l) (r := r) ρ hnρ hbudget
    rw [← hu.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hbudget.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hp : 0 < ρ n := lt_of_le_of_ne (hρ n)
      (by intro h; rw [← h, mul_zero] at hb; exact lt_irrefl _ hb)
    exact mul_le_mul_right (boundedMean_minimax_le (p := p) hlr hn hp)
      (ENNReal.ofReal ((n : ℝ)^2 * ρ n))

/-- Main-text bounded-mean proposition in all three nondegenerate regimes.
The displayed finite-sample expression is the Gaussian-release upper bound,
and the conclusion states its exact extended-real ratio form. -/
theorem boundedMean_global_risk_asymptotic
    (hp : 0 < p) (hlr : l < r) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hregime :
      Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0) ∨
      (∃ lam : ℝ, 0 < lam ∧
        Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) ∨
      Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ =>
      privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
        boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ /
        ENNReal.ofReal ((p : ℝ) * (r - l)^2 / (4 * n) +
          (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ n)))) atTop (𝓝 1) := by
  let a : ℕ → ℝ≥0∞ := fun n =>
    privateMinimaxRisk (fun P : BoundedMeanLaw p l r => (P : Measure (MeanBox p l r)))
      boundedMean n (ρ n) (ContinuousLinearMap.id ℝ (E p)) Set.univ
  let b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    ((p : ℝ) * (r - l)^2 / (4 * n) +
      (p : ℝ)^2 * (r - l)^2 / (2 * ((n : ℝ)^2 * ρ n)))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hΔ : 0 < r - l := sub_pos.mpr hlr
  have hs0 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsT : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (n : ℝ) ≠ ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  have hstrong0 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ)^2 * ρ n) ≠ 0 := by
    filter_upwards [hbudget.eventually_gt_atTop 0] with n hn
    exact (ENNReal.ofReal_pos.mpr hn).ne'
  have hstrongT : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ)^2 * ρ n) ≠ ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  rcases hregime with hzero | hfinite | hinfty
  · have hA : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) * a n) atTop
        (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
      simpa [a] using boundedMean_private_minimax_tendsto hlr ρ hρ hzero hbudget
    have hB : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^2 * ρ n) * b n) atTop
        (𝓝 (ENNReal.ofReal ((p : ℝ)^2 * (r - l)^2 / 2))) := by
      simpa [b] using boundedMean_private_bound_tendsto ρ hzero hbudget
    have hC : 0 < (p : ℝ)^2 * (r - l)^2 / 2 := by positivity
    change Tendsto (fun n => a n / b n) atTop (𝓝 1)
    exact boundedMean_ratio_of_scaled_limits a b
      (fun n => ENNReal.ofReal ((n : ℝ)^2 * ρ n)) _ hA hB
      (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top hstrong0 hstrongT
  · obtain ⟨lam, hlam_pos, hlam⟩ := hfinite
    have hA : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * a n) atTop
        (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
      simpa [a] using boundedMean_transition_minimax_tendsto hlr ρ hρ hlam_pos hlam
    have hB : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * b n) atTop
        (𝓝 (ENNReal.ofReal ((r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam))))) := by
      simpa [b] using boundedMean_transition_bound_tendsto ρ hlam_pos hlam
    have hC : 0 < (r - l)^2 * ((p : ℝ) / 4 + (p : ℝ)^2 / (2 * lam)) := by positivity
    change Tendsto (fun n => a n / b n) atTop (𝓝 1)
    exact boundedMean_ratio_of_scaled_limits a b (fun n => ENNReal.ofReal (n : ℝ)) _ hA hB
      (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top hs0 hsT
  · have hA : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * a n) atTop
        (𝓝 (ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4))) := by
      simpa [a] using boundedMean_sampling_minimax_tendsto hlr ρ hρ hinfty
    have hB : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) * b n) atTop
        (𝓝 (ENNReal.ofReal ((p : ℝ) * (r - l)^2 / 4))) := by
      simpa [b] using boundedMean_sampling_bound_tendsto ρ hinfty
    have hC : 0 < (p : ℝ) * (r - l)^2 / 4 := by positivity
    change Tendsto (fun n => a n / b n) atTop (𝓝 1)
    exact boundedMean_ratio_of_scaled_limits a b (fun n => ENNReal.ofReal (n : ℝ)) _ hA hB
      (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top hs0 hsT

end FormalDP
end
