import FormalDP.Statistics.Models.StratifiedBinaryCategorical
import FormalDP.Papers.PreciseEfficiency.Applications.StratifiedBinaryProfile
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer

/-!
# Exact experiment transport for stratified binary rates

Source: the finite-alphabet reduction in the proof of
`thm:stratified-binary-efficiency`, DP supplement Section S9.
Both the raw-record minimax class and the full zero-sum count input retain
their original privacy constraints under the complete category relabelling.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix BigOperators RealInnerProductSpace Topology
namespace FormalDP
variable {m d : ℕ}

/-- Restore the baseline coordinate and then decode every original record. -/
def stratifiedBinaryCountDecode (e : StratifiedBinaryRecord m ≃ Option (Fin d)) :
    E d ≃L[ℝ] CountChannelCentered (StratifiedBinaryRecord m) :=
  countStateCenteredEquiv.trans (CountChannelCentered.reindex e).symm.toContinuousLinearEquiv

theorem stratifiedBinaryCountDecode_apply (e : StratifiedBinaryRecord m ≃ Option (Fin d))
    (z : E d) (x : StratifiedBinaryRecord m) :
    (stratifiedBinaryCountDecode e z).val x =
      (categoricalBaselineMatrix d *ᵥ WithLp.ofLp z) (e x) := by
  exact congrFun (countStateCenteredEmbedding_val z) (e x)

/-- The same baseline restoration as a full-coordinate Euclidean matrix. -/
def stratifiedBinaryCountMatrix (e : StratifiedBinaryRecord m ≃ Option (Fin d)) :
    Matrix (StratifiedBinaryRecord m) (Fin d) ℝ :=
  fun x i => categoricalBaselineMatrix d (e x) i

namespace StratifiedBinaryDesign
variable (D : StratifiedBinaryDesign m) (e : StratifiedBinaryRecord m ≃ Option (Fin d))

/-- Exact equality over every raw-data-private estimator, on any part of the
closed parameter cube and for every nonnegative finite budget. -/
theorem closedCategorical_minimax_eq {p : ℕ}
    (target : StratifiedBinaryParameter m → E p) (n : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E p →L[ℝ] E p) (T : Set (StratifiedBinaryParameter m)) :
    approxDPMinimaxRisk D.law target n ε δ W T =
      approxDPMinimaxRisk (fun θ => closedCategoricalLaw (D.closedCategoricalParameter e θ))
        target n ε δ W T := by
  let E : StratifiedBinaryRecord m ≃ᵐ Option (Fin d) :=
    ⟨e, measurable_of_finite _, measurable_of_finite _⟩
  exact approxDPMinimaxRisk_measurableEquiv D.law _ E
    (D.closedCategoricalParameter_law e) target n hε hδ W T

theorem categorical_minimax_eq {p : ℕ}
    (target : stratifiedBinaryDomain m → E p) (n : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E p →L[ℝ] E p) (T : Set (stratifiedBinaryDomain m)) :
    approxDPMinimaxRisk (fun θ => D.law (stratifiedBinaryInteriorParameter θ))
        target n ε δ W T =
      approxDPMinimaxRisk (fun θ => categoricalLaw (D.categoricalParameter e θ.val))
        target n ε δ W T := by
  let E : StratifiedBinaryRecord m ≃ᵐ Option (Fin d) :=
    ⟨e, measurable_of_finite _, measurable_of_finite _⟩
  exact approxDPMinimaxRisk_measurableEquiv _ _ E
    (D.categoricalParameter_law e) target n hε hδ W T

/-- Decode an arbitrary original estimator on categorical records; its actual
output law is preserved, without any boundedness or moment assumptions. -/
theorem categorical_decode_output {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism (StratifiedBinaryRecord m) Z n) (θ : stratifiedBinaryDomain m) :
    (M.mapRecords e.symm (measurable_of_finite _)).kernel ∘ₘ
        iidLaw (categoricalLaw (D.categoricalParameter e θ.val)) n =
      M.kernel ∘ₘ iidLaw (D.law (stratifiedBinaryInteriorParameter θ)) n := by
  rw [Mechanism.mapRecords_iidLaw, D.categoricalParameter_law_decode]

theorem categorical_decode_risk {p n : ℕ}
    (M : EstimatorKernel (StratifiedBinaryRecord m) n p)
    (target : stratifiedBinaryDomain m → E p) (W : E p →L[ℝ] E p)
    (θ : stratifiedBinaryDomain m) :
    iidQuadraticRisk (fun t => categoricalLaw (D.categoricalParameter e t.val)) target
        (M.mapRecords e.symm (measurable_of_finite _)) W θ =
      iidQuadraticRisk (fun t => D.law (stratifiedBinaryInteriorParameter t)) target M W θ := by
  rw [iidQuadraticRisk_output, iidQuadraticRisk_output]
  simp only [iidOutputLaw]
  rw [D.categorical_decode_output]

/-- The categorical derivative decodes to the exact original score slice. -/
theorem categoricalCountDecode_derivative (h : E m) :
    stratifiedBinaryCountDecode e (D.categoricalDerivative e h) = D.countSlice h := by
  apply Subtype.ext
  funext x
  rw [stratifiedBinaryCountDecode_apply, D.categoricalDerivative_full, e.symm_apply_apply]
  exact congrFun (D.countSlice_matrix h).symm x

/-- All cross-covariances are restored, including the singular zero-sum
direction; the matrix is the actual balanced multinomial covariance. -/
theorem categoricalCountMatrix_covariance :
    stratifiedBinaryCountMatrix e *
        categoricalCovariance (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val).val *
          (stratifiedBinaryCountMatrix e).transpose = D.centerCountCovariance := by
  let q := D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val
  have hw (a : Option (Fin d)) : categoricalWeight q.val a = D.centerMass (e.symm a) := by
    rw [D.categoricalParameter_weight e (stratifiedBinaryInteriorCenter m),
      stratifiedBinaryInteriorParameter_center, D.recordWeight_center]
  have hc := categoricalBaselineMatrix_covariance (categoricalWeight q.val)
    (categoricalWeight_sum q.val)
  ext x y
  change (categoricalBaselineMatrix d * categoricalCovariance q.val *
    (categoricalBaselineMatrix d).transpose) (e x) (e y) = _
  change (categoricalBaselineMatrix d * categoricalCovariance q.val *
    (categoricalBaselineMatrix d).transpose) = _ at hc
  rw [hc]
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hw, e.symm_apply_apply,
    centerCountCovariance]
  by_cases hxy : x = y
  · subst y
    simp [hw]
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (e.injective.ne hxy)]

/-- Baseline restoration identifies the entire Gaussian covariance quadratic
form, rather than only the efficient-coordinate covariance. -/
theorem categoricalCountMatrix_quadratic
    (t : EuclideanSpace ℝ (StratifiedBinaryRecord m)) :
    ⟪gaussianMatrixMap (stratifiedBinaryCountMatrix e).transpose t,
      categoricalCountCovarianceOperator
        (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val)
        (gaussianMatrixMap (stratifiedBinaryCountMatrix e).transpose t)⟫ =
      t ⬝ᵥ (D.centerCountCovariance *ᵥ t) := by
  rw [← operatorMatrix_quadratic]
  simp only [categoricalCountCovarianceOperator, ContinuousLinearEquiv.apply_symm_apply,
    gaussianMatrixMap_apply, WithLp.ofLp_toLp]
  rw [← D.categoricalCountMatrix_covariance e]
  conv_rhs =>
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [star_trivial]

/-- The actual categorical count Gaussian, decoded into all original record
coordinates, equals the balanced multinomial Gaussian. -/
theorem categoricalCountGaussian_fullLaw :
    (translatedCategoricalGaussianLaw
      (categoricalCountCovarianceFactor
        (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val)) 0 : Measure (E d)).map
          (gaussianMatrixMap (stratifiedBinaryCountMatrix e)) = D.centerCountGaussian := by
  apply Measure.ext_of_charFun
  ext t
  have he : charFun ((translatedCategoricalGaussianLaw
      (categoricalCountCovarianceFactor
        (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val)) 0 : Measure (E d)).map
          (gaussianMatrixMap (stratifiedBinaryCountMatrix e))) t =
      charFun (translatedCategoricalGaussianLaw
        (categoricalCountCovarianceFactor
          (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val)) 0 : Measure (E d))
            (gaussianMatrixMap (stratifiedBinaryCountMatrix e).transpose t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    have hi : ⟪gaussianMatrixMap (stratifiedBinaryCountMatrix e) z, t⟫ =
        ⟪z, gaussianMatrixMap (stratifiedBinaryCountMatrix e).transpose t⟫ :=
      (real_inner_comm _ _).trans
        ((gaussianMatrixMap_inner _ _ _).trans (real_inner_comm _ _))
    rw [hi]
  rw [he, charFun_categoricalCountGaussian, D.categoricalCountMatrix_quadratic,
    centerCountGaussian, charFun_multivariateGaussian D.centerCountCovariance_posSemidef]
  simp [neg_div]

/-- The full Euclidean restoration is already zero sum, so projection into
the original half-L¹ space does not change any coordinate. -/
theorem categoricalCountGaussian_projection (z : E d) :
    D.centerCountProjection (gaussianMatrixMap (stratifiedBinaryCountMatrix e) z) =
      stratifiedBinaryCountDecode e z := by
  have hv : (gaussianMatrixMap (stratifiedBinaryCountMatrix e) z).ofLp =
      (stratifiedBinaryCountDecode e z).val := by
    funext x
    rw [stratifiedBinaryCountDecode_apply]
    rfl
  apply Subtype.ext
  funext x
  rw [centerCountProjection_apply]
  change (gaussianMatrixMap (stratifiedBinaryCountMatrix e) z).ofLp x - D.centerMass x *
    (∑ y, (gaussianMatrixMap (stratifiedBinaryCountMatrix e) z).ofLp y) = _
  rw [hv, (stratifiedBinaryCountDecode e z).property, mul_zero, sub_zero]

/-- Exact law in the original zero-sum half-L¹ space, preserving singular
Gaussian directions and the complete ambient profile domain. -/
theorem categoricalCountGaussian_decodedLaw :
    (translatedCategoricalGaussianLaw
      (categoricalCountCovarianceFactor
        (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val)) 0 : Measure (E d)).map
          (stratifiedBinaryCountDecode e) = D.centeredCountGaussianLaw := by
  rw [centeredCountGaussianLaw, ← D.categoricalCountGaussian_fullLaw e,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact (D.categoricalCountGaussian_projection e z).symm

/-- The literal finite-alphabet limit input becomes the original full-count
location experiment after decoding. In particular, λ=0 is retained exactly. -/
theorem categoricalCountLimit_decodedLaw (lam L : ℝ) (h : E m) :
    (countStateLimitLaw
      (categoricalCountCovarianceFactor
        (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val))
      lam L (D.categoricalDerivative e h) : Measure (E d)).map
        (stratifiedBinaryCountDecode e) =
      D.centeredCountGaussianLaw.map (fun g => L • D.countSlice h + Real.sqrt lam • g) := by
  rw [← D.categoricalCountGaussian_decodedLaw e]
  simp only [countStateLimitLaw, translatedCategoricalGaussianLaw_coe,
    zero_add, Measure.map_id']
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_def, smul_apply, map_add, map_smul,
    D.categoricalCountDecode_derivative]

/-- The actual input of the finite-alphabet lower bound, in its unchanged
baseline-category count coordinates. -/
def categoricalCountInput (lam L : ℝ) (h : E m) :
    ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
  (countStateLimitLaw
    (categoricalCountCovarianceFactor
      (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val))
    lam L (D.categoricalDerivative e h)).map countStateCenteredEmbedding_measurable.aemeasurable

theorem categoricalCountInput_decodeLaw (lam L : ℝ) (h : E m) :
    (D.categoricalCountInput e lam L h : Measure _).map (CountChannelCentered.reindex e).symm =
      (D.countProfileInput L (Real.sqrt lam) h : Measure _) := by
  rw [categoricalCountInput, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (CountChannelCentered.reindex e).symm.continuous.measurable
      countStateCenteredEmbedding_measurable]
  exact D.categoricalCountLimit_decodedLaw e lam L h

/-- The exact constant in the same full profile class and Gaussian input
used by the finite-alphabet sample lower bound. -/
theorem categoricalCount_profile_value {κ : ℝ} (lam : ℝ) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (⨅ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m),
      ⨆ h : E m, profileRisk K
        (D.categoricalCountInput e lam (Real.sqrt (1+lam)) h : Measure _)
        (quadraticLoss (coordinateWeightOperator w) h)) =
      ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
        scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) := by
  have he := profileMinimaxRisk_isometryEquiv
    (CountChannelCentered.reindex e).symm.toIsometryEquiv
    (CountChannelCentered.reindex e).symm.continuous.measurable
    (CountChannelCentered.reindex e).continuous.measurable hκ hκ1
    (fun h => (D.categoricalCountInput e lam (Real.sqrt (1+lam)) h : Measure _))
    (fun h => quadraticLoss (coordinateWeightOperator w) h)
    (fun h => measurable_quadraticLoss _ h)
  change (⨅ K : ProfileKernel κ (CountChannelCentered (StratifiedBinaryRecord m)) (E m),
    ⨆ h, profileRisk K ((D.categoricalCountInput e lam (Real.sqrt (1+lam)) h : Measure _).map
      (CountChannelCentered.reindex e).symm) (quadraticLoss (coordinateWeightOperator w) h)) = _ at he
  simp_rw [D.categoricalCountInput_decodeLaw] at he
  rw [← he]
  exact D.countProfileMinimaxRisk_finite lam hlam hκ hκ1 w hw

/-- The full-window value consumed by the original finite-alphabet transfer
theorem is now evaluated without an external Gaussian or constant certificate. -/
theorem categoricalCount_value {κ : ℝ} (lam : ℝ) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    dpExpandingWindowValue κ (D.categoricalCountInput e lam (Real.sqrt (1+lam)))
      (fun h z => quadraticLoss (coordinateWeightOperator w) h z) Set.univ =
      ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
        scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) := by
  have he := D.categoricalCount_profile_value e lam hlam hκ hκ1 w hw
  simp_rw [profileRisk_eq_bind _ _ _ (measurable_quadraticLoss _ _)] at he
  simpa only [dpExpandingWindowValue, dpExpandingWindowRisk, dpExpandingWindowPointRisk,
    Set.mem_univ, iSup_pos] using he

/-- The original sample experiment inherits the full finite-regime lower
bound for every globally private mechanism sequence. The parameter sets need
only contain each fixed local direction eventually; no slow-window choice
or bound on the competitor's moments is required. -/
private theorem categorical_sequence_liminf
    (θ₀ : stratifiedBinaryDomain m)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (StratifiedBinaryRecord m) n m)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = θ₀.val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    dpExpandingWindowValue κ (fun h =>
      (countStateLimitLaw (categoricalCountCovarianceFactor (D.categoricalParameter D.recordEquiv θ₀.val))
        lam (Real.sqrt (1+lam)) (D.categoricalDerivative D.recordEquiv h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss (coordinateWeightOperator w) h z) Set.univ ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
          (coordinateWeightOperator w) (T n)) atTop := by
  let e := D.recordEquiv
  let N := fun n => (M n).mapRecords e.symm (measurable_of_finite _)
  let S := fun n => {t : E m | ∃ θ : stratifiedBinaryDomain m,
    θ.val = t ∧ stratifiedBinaryInteriorParameter θ ∈ T n}
  have hN (n : ℕ) : IsApproxDP (N n) (ε n) (δ n) :=
    (M n).mapRecords_isApproxDP e.symm (measurable_of_finite _) (hε n) (hδ n) (hM n)
  have hbound := countChannelModel_value_le_sequence_liminf
    (D.categoricalParameter e) θ₀.val (D.categoricalDerivative e)
    (D.categoricalParameter_hasFDerivAt e θ₀.property)
    id (ContinuousLinearMap.id ℝ (E m)) (hasFDerivAt_id _) (coordinateWeightOperator w)
    (coordinateWeightOperator_positiveDefinite w hw) ε δ hε hδ hτ hlam hk N hN
    Set.univ S (fun h _ => hT h)
  refine hbound.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault))
  apply mul_le_mul_right
  apply iSup_le
  intro t
  obtain ⟨θ, hθ, hmem⟩ := t.property
  change iidQuadraticRisk (fun t => categoricalLaw (D.categoricalParameter e t)) id
    (N n) (coordinateWeightOperator w) t.val ≤ _
  rw [← hθ]
  change iidQuadraticRisk (fun t : stratifiedBinaryDomain m =>
      categoricalLaw (D.categoricalParameter e t.val)) (fun t => t.val)
    ((M n).mapRecords e.symm (measurable_of_finite _)) (coordinateWeightOperator w) θ ≤ _
  rw [D.categorical_decode_risk]
  exact le_worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
    (coordinateWeightOperator w) (T n) (stratifiedBinaryInteriorParameter θ) hmem

/-- Finite-regime lower bound at the balanced center in the original experiment. -/
theorem sequence_finite_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (StratifiedBinaryRecord m) n m)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
      scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
          (coordinateWeightOperator w) (T n)) atTop := by
  let e := D.recordEquiv
  have hbound := D.categorical_sequence_liminf (stratifiedBinaryInteriorCenter m)
    w hw ε δ hε hδ hτ hlam hk M hM T hT
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hlam0 : 0 ≤ lam := ge_of_tendsto hlam
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  change dpExpandingWindowValue κ (D.categoricalCountInput e lam (Real.sqrt (1+lam)))
    (fun h z => quadraticLoss (coordinateWeightOperator w) h z) Set.univ ≤ _ at hbound
  rw [D.categoricalCount_value e lam hlam0 hκ hκ1 w hw] at hbound
  exact hbound

/-- The sequence lower bound implies the full original-record minimax lower
bound, with the infimum taken separately at every sample size. -/
theorem minimax_finite_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = (stratifiedBinaryInteriorCenter m).val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
      scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w) (T n)) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences D.law stratifiedBinaryParameterVector
    ε δ hε hδ (coordinateWeightOperator w) T _ _).mpr
  intro M
  exact D.sequence_finite_liminf w hw ε δ hε hδ hτ hlam hk
    (fun n => (M n).val) (fun n => (M n).property) T hT

/-- Every fixed direction is eventually an actual interior parameter because
the physical local scale tends to zero. -/
theorem localDirection_eventually_interior
    (θ₀ : stratifiedBinaryDomain m) (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) (h : E m) :
    ∀ᶠ n in atTop, θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∈
      stratifiedBinaryDomain m := by
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have ht : Tendsto (fun n => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)
      atTop (𝓝 θ₀.val) := by
    simpa only [zero_smul, add_zero] using (hσ.smul_const h).const_add θ₀.val
  exact ht.eventually ((stratifiedBinaryDomain_isOpen m).mem_nhds θ₀.property)

/-- The exact finite-regime lower constant for the original whole parameter
cube. The mechanism class remains private on every raw dataset. -/
theorem global_minimax_finite_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
      scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w) Set.univ) atTop := by
  apply D.minimax_finite_liminf w hw ε δ hε hδ hτ hlam hk (fun _ => Set.univ)
  intro h
  filter_upwards [localDirection_eventually_interior (stratifiedBinaryInteriorCenter m) ε δ hτ h]
    with n hn
  exact ⟨⟨_, hn⟩, rfl, Set.mem_univ _⟩

/-- The finite-regime lower bound holds on every diverging original weighted
L¹ window at the balanced center. Physical shrinkage is not needed for this
lower bound, so all the manuscript's admissible windows are covered. -/
theorem local_minimax_finite_liminf
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ENNReal.ofReal ((lam * ∑ i, w i / (4 * D.weight i) +
      scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) / (1+lam)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w)
          {θ | stratifiedBinaryParameterVector θ ∈
            (fun h => (stratifiedBinaryInteriorCenter m).val +
              Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | weightedCoordinateNorm D.weight h ≤ R n}}) atTop := by
  apply D.minimax_finite_liminf w hw ε δ hε hδ hτ hlam hk
  intro h
  filter_upwards [localDirection_eventually_interior (stratifiedBinaryInteriorCenter m) ε δ hτ h,
    hR.eventually_ge_atTop (weightedCoordinateNorm D.weight h)] with n hn hRn
  refine ⟨⟨_, hn⟩, rfl, ?_⟩
  exact ⟨h, hRn, rfl⟩

/-- The privacy limit is the same at every interior center: the limiting count
input is the deterministic derivative slice, independent of the center. -/
theorem sequence_privacy_liminf
    (θ₀ : stratifiedBinaryDomain m)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (StratifiedBinaryRecord m) n m)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = θ₀.val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk D.law stratifiedBinaryParameterVector (M n)
          (coordinateWeightOperator w) (T n)) atTop := by
  let e := D.recordEquiv
  have hbound := D.categorical_sequence_liminf θ₀ w hw ε δ hε hδ hτ hlam hk M hM T hT
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hinput : (fun h =>
      (countStateLimitLaw (categoricalCountCovarianceFactor (D.categoricalParameter e θ₀.val))
        0 (Real.sqrt (1+0)) (D.categoricalDerivative e h)).map
          countStateCenteredEmbedding_measurable.aemeasurable) =
      D.categoricalCountInput e 0 (Real.sqrt (1+0)) := by
    funext h
    have hz : countStateLimitLaw
        (categoricalCountCovarianceFactor (D.categoricalParameter e θ₀.val))
        0 (Real.sqrt (1+0)) (D.categoricalDerivative e h) =
        countStateLimitLaw
          (categoricalCountCovarianceFactor (D.categoricalParameter e (stratifiedBinaryInteriorCenter m).val))
          0 (Real.sqrt (1+0)) (D.categoricalDerivative e h) := by
      unfold countStateLimitLaw
      rw [Real.sqrt_zero]
      congr 1
      ext x i
      simp
    exact congrArg (fun P : ProbabilityMeasure (E (2*m-1)) =>
      P.map countStateCenteredEmbedding_measurable.aemeasurable) hz
  rw [hinput, D.categoricalCount_value e 0 (by norm_num) hκ hκ1 w hw] at hbound
  simpa only [zero_mul, zero_add, add_zero, div_one] using hbound

/-- Full private minimax lower bound at an arbitrary interior center. -/
theorem minimax_privacy_liminf
    (θ₀ : stratifiedBinaryDomain m)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (T : ℕ → Set (StratifiedBinaryParameter m))
    (hT : ∀ h : E m, ∀ᶠ n in atTop, ∃ θ : stratifiedBinaryDomain m,
      θ.val = θ₀.val +
        Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∧ stratifiedBinaryInteriorParameter θ ∈ T n) :
    ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w) (T n)) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences D.law stratifiedBinaryParameterVector
    ε δ hε hδ (coordinateWeightOperator w) T _ _).mpr
  intro M
  exact D.sequence_privacy_liminf θ₀ w hw ε δ hε hδ hτ hlam hk
    (fun n => (M n).val) (fun n => (M n).property) T hT

/-- Every diverging original window at every interior center has the same
privacy-dominated lower constant. -/
theorem local_minimax_privacy_liminf
    (θ₀ : stratifiedBinaryDomain m)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ENNReal.ofReal (scalarProfileMoment κ * ∑ i, w i / (D.weight i)^2) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk D.law stratifiedBinaryParameterVector n (ε n) (δ n)
          (coordinateWeightOperator w)
          {θ | stratifiedBinaryParameterVector θ ∈
            (fun h => θ₀.val +
              Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | weightedCoordinateNorm D.weight h ≤ R n}}) atTop := by
  apply D.minimax_privacy_liminf θ₀ w hw ε δ hε hδ hτ hlam hk
  intro h
  filter_upwards [localDirection_eventually_interior θ₀ ε δ hτ h,
    hR.eventually_ge_atTop (weightedCoordinateNorm D.weight h)] with n hn hRn
  refine ⟨⟨_, hn⟩, rfl, ?_⟩
  exact ⟨h, hRn, rfl⟩

end StratifiedBinaryDesign
end FormalDP
